/-
Natural equivalences over the nerve of a category compose and reverse.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.Rectification.HomotopyComposite
import Canon.Bridge.Proofs.InfinityCat.Rectification.Prism
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn

/-!
# Natural equivalences over the nerve of a category

Into a quasicategory over the nerve of a category, natural equivalences over the base are
reflexive, symmetric and transitive: the horn fillers of invertible transformations lie over the
base automatically, as a triangle of a nerve is determined by two of its edges when the third is
an identity.

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.trans_of_nerve`
* `InfinityCat.AreNaturallyEquivalentOver.symm_of_nerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Rectification (nerve_δ_two_eq_δ_one)

namespace InfinityCat

noncomputable section

variable {B X X' : SSet.{u}}

/-- An invertible transformation in terms of the edges over the vertices. -/
theorem isInvertibleTransformation_iff_edges [Quasicategory X] (h : B ⊗ Δ[1] ⟶ X) :
    IsInvertibleTransformation h ↔
      ∀ b : B _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' (h.app _ (B.σ 0 b, stdSimplex.objMk₁ 1))) := by
  refine (isInvertibleTransformation_iff_isInvertible (Homotopy.ofCylinder h rfl rfl)).trans ?_
  exact forall_congr' fun b =>
    ⟨fun hb => isEquivalenceEdge_of_edge_eq (e := (Homotopy.ofCylinder h rfl rfl).track b) rfl hb,
      fun hb => isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl hb⟩

variable [Quasicategory X]

/-- A map that agrees with a degenerate one is invertible on the vertices. -/
theorem isInvertibleTransformation_fst (f : B ⟶ X) :
    IsInvertibleTransformation (fst B Δ[1] ≫ f) :=
  (isInvertibleTransformation_iff_edges _).2 fun b => isEquivalenceEdge_of_edge_eq
    (e := Edge.mk' _) (NatTrans.naturality_apply f (SimplexCategory.σ 0).op b).symm
    (isEquivalenceEdge_σ (f.app _ b))

/-- Natural equivalence over an inner fibration is reflexive. -/
theorem AreNaturallyEquivalentOver.refl_of_quasicategory {S : SSet.{u}} (q : X ⟶ S)
    [InnerFibration q] (f : B ⟶ X) : AreNaturallyEquivalentOver q f f :=
  areNaturallyEquivalentOver_of_transformation (fst _ _ ≫ f) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc]) (by rw [Category.assoc]) (isInvertibleTransformation_fst f)

/-- Natural equivalence over a base is kept by restriction. -/
theorem AreNaturallyEquivalentOver.precomp_of_quasicategory {S A : SSet.{u}} {q : X ⟶ S}
    {f g : B ⟶ X} (h : AreNaturallyEquivalentOver q f g) (k : A ⟶ B) :
    AreNaturallyEquivalentOver q (k ≫ f) (k ≫ g) := by
  have := h.innerFibration
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (k ▷ _ ≫ H)
    (by rw [ι₀_comp_assoc, h₀]) (by rw [ι₁_comp_assoc, h₁])
    (by rw [Category.assoc, hq, whiskerRight_fst_assoc, Category.assoc])
    ((isInvertibleTransformation_iff_edges _).2 fun a => ?_)
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    ((isInvertibleTransformation_iff_edges H).1 hH (k.app _ a))
  exact congrArg (fun z => H.app _ (z, stdSimplex.objMk₁ 1))
    (NatTrans.naturality_apply k (SimplexCategory.σ 0).op a).symm

/-- Natural equivalence is kept by maps over the base. -/
theorem AreNaturallyEquivalentOver.postcomp_of_quasicategory [Quasicategory X'] {S : SSet.{u}}
    {q : X ⟶ S} {q' : X' ⟶ S} [InnerFibration q'] (φ : X ⟶ X') (hφ : φ ≫ q' = q) {f g : B ⟶ X}
    (h : AreNaturallyEquivalentOver q f g) :
    AreNaturallyEquivalentOver q' (f ≫ φ) (g ≫ φ) := by
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (H ≫ φ) (by rw [← Category.assoc, h₀])
    (by rw [← Category.assoc, h₁]) (by simp only [Category.assoc, hφ, hq])
    ((isInvertibleTransformation_iff_edges _).2 fun a => ?_)
  exact isEquivalenceEdge_mk'_app ((isInvertibleTransformation_iff_edges H).1 hH a) φ

variable {C : Type u} [Category.{0} C] {π : X ⟶ nerve C}

omit [Quasicategory X] in
/-- A map of `B ⊗ Δ[2]` to a nerve that is constant on the last side of the triangle and on one
other is constant on the third. -/
theorem nerve_third_side {i c : Fin 3} (hcov : ∀ a : Fin 3, a = i ∨ a = 0 ∨ a = c) (hi₀ : i ≠ 0)
    (hic : i ≠ c) (hc₀ : c ≠ 0) (k : B ⊗ Δ[2] ⟶ nerve C) (β : B ⟶ nerve C)
    (h₀ : B ◁ SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ k = fst _ _ ≫ β)
    (hc : B ◁ SSet.stdSimplex.map (SimplexCategory.δ c) ≫ k = fst _ _ ≫ β) :
    B ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ k = fst _ _ ≫ β := by
  have side : ∀ (a : Fin 3) (Δ : SimplexCategoryᵒᵖ) (x : B.obj Δ) (s : (Δ[1] : SSet.{u}).obj Δ),
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) ≫ k = fst _ _ ≫ β →
        k.app Δ (x, (SSet.stdSimplex.map (SimplexCategory.δ a)).app Δ s) = β.app Δ x :=
    fun a Δ x s h => ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) ((x, s) : (B ⊗ Δ[1]).obj Δ)
  have corner : ∀ (v : Fin 3) (Δ : SimplexCategoryᵒᵖ) (x : B.obj Δ),
      k.app Δ (x, stdSimplex.const 2 v Δ) = β.app Δ x := fun v Δ x => by
    obtain ⟨a, ha, hva⟩ : ∃ a : Fin 3, (a = 0 ∨ a = c) ∧ v ≠ a := by
      rcases eq_or_ne v 0 with h | h
      · exact ⟨c, Or.inr rfl, fun e => hc₀ (e.symm.trans h)⟩
      · exact ⟨0, Or.inl rfl, h⟩
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hva
    refine Eq.trans ?_
      (side a Δ x (stdSimplex.const 1 l Δ) (ha.elim (fun e => e ▸ h₀) fun e => e ▸ hc))
    exact congrArg (k.app Δ) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  refine Rectification.nerve_hom_ext fun e => ?_
  obtain ⟨x, s⟩ := e
  obtain ⟨l, rfl⟩ := stdSimplex.objMk₁_surjective s
  show k.app _ (x, _) = β.app _ x
  fin_cases l
  · refine Eq.trans ?_ (corner (i.succAbove 1) _ x)
    exact congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl))
  · let w : (B ⊗ Δ[2] : SSet.{u}) _⦋2⦌ := (B.σ 1 x, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
    have face : ∀ a : Fin 3, (nerve C).δ a (k.app _ w) =
        k.app _ (B.δ a (B.σ 1 x), (SSet.stdSimplex.map (SimplexCategory.δ a)).app _
          (stdSimplex.objMk₁ 1)) := fun a => by
      refine (NatTrans.naturality_apply k (SimplexCategory.δ a).op w).symm.trans ?_
      exact congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun m => by
        fin_cases m <;> rfl))
    have hdeg : (nerve C).δ 0 (k.app _ w) = (nerve C).σ 0 (β.app _ (B.δ 0 x)) := by
      rw [face, side 0 _ _ _ h₀, ← σ_naturality_apply]
      exact congrArg (β.app _) (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl x)
    have hside : ∀ a : Fin 3, a ≠ 0 → B.δ a (B.σ 1 x) = x := fun a ha => by
      fin_cases a
      · exact absurd rfl ha
      · exact δ_comp_σ_self_apply (i := (1 : Fin 2)) x
      · exact δ_comp_σ_succ_apply (i := (1 : Fin 2)) x
    have key := nerve_δ_two_eq_δ_one hdeg
    rw [face, face] at key
    have hk : ∀ a : Fin 3, a ≠ 0 → k.app _ (B.δ a (B.σ 1 x),
        (SSet.stdSimplex.map (SimplexCategory.δ a)).app _ (stdSimplex.objMk₁ 1)) = β.app _ x := by
      have hc' := (side c _ (B.δ c (B.σ 1 x)) (stdSimplex.objMk₁ 1) hc).trans
        (congrArg (β.app _) (hside c hc₀))
      intro a ha
      fin_cases a <;> fin_cases c
      all_goals first
        | exact absurd rfl ha
        | exact absurd rfl hc₀
        | exact hc'
        | exact key.trans hc'
        | exact key.symm.trans hc'
    exact (congrArg (fun y => k.app _ (y, _)) (hside i hi₀).symm).trans (hk i hi₀)
  · refine Eq.trans ?_ (corner (i.succAbove 0) _ x)
    exact congrArg (k.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl))

/-- Two invertible transformations which agree at the vertex they share are two sides of a triangle
of transformations whose third side is invertible. -/
theorem exists_triangle {i r c : Fin 3} {j k : Fin 2} (hcov : ∀ a : Fin 3, a = i ∨ a = r ∨ a = c)
    (hir : i ≠ r) (hic : i ≠ c) (hk : ∀ a : Fin 2, k.predAbove (r.succAbove a) = a)
    (hj : ∀ a : Fin 2, j.predAbove (c.succAbove a) = a) {F L : B ⊗ Δ[1] ⟶ X}
    (hF : IsInvertibleTransformation F) (hL : IsInvertibleTransformation L)
    (hFL : ∀ Δ (x : B.obj Δ),
      F.app Δ (x, stdSimplex.const 1 (k.predAbove i) Δ) =
        L.app Δ (x, stdSimplex.const 1 (j.predAbove i) Δ)) :
    ∃ G : B ⊗ Δ[2] ⟶ X,
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ r) ≫ G = F ∧
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ c) ≫ G = L ∧
      IsInvertibleTransformation (B ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ G) := by
  rw [isInvertibleTransformation_iff_edges] at hF hL
  let W : SSet.{u} := B ⊗ Δ[2]
  let P : Fin 3 → W.Subcomplex := fun a =>
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ a}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let Λ : W.Subcomplex := (⊥ : B.Subcomplex).unionProd (Λ[2, i] : (Δ[2] : SSet.{u}).Subcomplex)
  have hΛ : Λ ≤ P r ⊔ P c := by
    rintro d z (⟨-, hz⟩ | ⟨hz, -⟩)
    · by_contra hne
      refine hz (Set.eq_univ_of_forall fun a => ?_)
      rcases hcov a with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by_contra fun h => hne (Or.inl fun l hl => h ⟨l, hl⟩))
      · exact Or.inl (by_contra fun h => hne (Or.inr fun l hl => h ⟨l, hl⟩))
    · exact hz.elim
  obtain ⟨f, hfP, hfQ⟩ := exists_glue (P r) (P c) Λ hΛ
    ((P r).ι ≫ B ◁ SSet.stdSimplex.map (SimplexCategory.σ k) ≫ F)
    ((P c).ι ≫ B ◁ SSet.stdSimplex.map (SimplexCategory.σ j) ≫ L) fun d z hP hQ => by
      have hv : ∀ l, stdSimplex.asOrderHom z.2 l = i := fun l =>
        (hcov _).resolve_right fun h => h.elim (hP l) (hQ l)
      show F.app d (z.1, (SSet.stdSimplex.map (SimplexCategory.σ k)).app d z.2) =
        L.app d (z.1, (SSet.stdSimplex.map (SimplexCategory.σ j)).app d z.2)
      rw [show (SSet.stdSimplex.map (SimplexCategory.σ k)).app d z.2 =
          stdSimplex.const 1 (k.predAbove i) d from
          stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove k) (hv l),
        show (SSet.stdSimplex.map (SimplexCategory.σ j)).app d z.2 =
          stdSimplex.const 1 (j.predAbove i) d from
          stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove j) (hv l)]
      exact hFL d z.1
  have hf : IsVerticallyInvertible f := fun b e hbe => by
    rcases hΛ _ hbe with h | h
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hfP _ _ _ h).symm
        (isEquivalenceEdge_cylinder (hF b) _)
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hfQ _ _ _ h).symm
        (isEquivalenceEdge_cylinder (hL b) _)
  obtain ⟨G, hG, hGe⟩ := exists_extension_horn hasEquivalenceHornFillers ⊥ i f hf
  have hmem : ∀ (a : Fin 3), a ≠ i → ∀ d (z : W.obj d), z ∈ (P a).obj d → z ∈ Λ.obj d :=
    fun a ha d z hz => Or.inl ⟨trivial, fun hs => by
      rcases Set.eq_univ_iff_forall.1 hs a with ⟨l, hl⟩ | hl
      · exact hz l hl
      · exact ha hl⟩
  have hval : ∀ d (z : W.obj d) (hz : z ∈ Λ.obj d), G.app d z = f.app d ⟨z, hz⟩ := fun d z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨z, hz⟩
  have hPδ : ∀ (a : Fin 3) d (x : B.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      ((x, (SSet.stdSimplex.map (SimplexCategory.δ a)).app d t) : W.obj d) ∈ (P a).obj d :=
    fun a d x t l => Fin.succAbove_ne a _
  have hsider : B ◁ SSet.stdSimplex.map (SimplexCategory.δ r) ≫ G = F := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine ((hval d _ (hmem r hir.symm d _ (hPδ r d x.1 x.2))).trans
      (hfP d _ _ (hPδ r d x.1 x.2))).trans ?_
    exact congrArg (F.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      hk (stdSimplex.asOrderHom x.2 l)))
  have hsidec : B ◁ SSet.stdSimplex.map (SimplexCategory.δ c) ≫ G = L := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine ((hval d _ (hmem c hic.symm d _ (hPδ c d x.1 x.2))).trans
      (hfQ d _ _ (hPδ c d x.1 x.2))).trans ?_
    exact congrArg (L.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      hj (stdSimplex.asOrderHom x.2 l)))
  exact ⟨G, hsider, hsidec, (isInvertibleTransformation_iff_edges _).2 fun b =>
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl (hGe b _)⟩

/-- In a triangle of transformations over a base nerve, two of whose sides, the last among them,
are constant over the base, the third is constant over it as well. -/
theorem exists_third_side {i c : Fin 3} {j : Fin 2} (hcov : ∀ a : Fin 3, a = i ∨ a = 0 ∨ a = c)
    (hi₀ : i ≠ 0) (hc₀ : c ≠ 0) (hic : i ≠ c)
    (hj : ∀ a : Fin 2, j.predAbove (c.succAbove a) = a) {F L : B ⊗ Δ[1] ⟶ X} {β : B ⟶ nerve C}
    (hF : IsInvertibleTransformation F) (hL : IsInvertibleTransformation L)
    (hFπ : F ≫ π = fst _ _ ≫ β) (hLπ : L ≫ π = fst _ _ ≫ β)
    (hFL : ∀ Δ (x : B.obj Δ),
      F.app Δ (x, stdSimplex.const 1 ((0 : Fin 2).predAbove i) Δ) =
        L.app Δ (x, stdSimplex.const 1 (j.predAbove i) Δ)) :
    ∃ G : B ⊗ Δ[2] ⟶ X,
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ G = F ∧
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ c) ≫ G = L ∧
      IsInvertibleTransformation (B ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ G) ∧
      B ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ G ≫ π = fst _ _ ≫ β := by
  obtain ⟨G, hside₀, hsidec, hG⟩ := exists_triangle (k := 0) hcov hi₀ hic
    (fun a => Fin.predAbove_succAbove 0 a) hj hF hL hFL
  refine ⟨G, hside₀, hsidec, hG, nerve_third_side hcov hi₀ hic hc₀ (G ≫ π) β ?_ ?_⟩
  · rw [← Category.assoc, hside₀, hFπ]
  · rw [← Category.assoc, hsidec, hLπ]

omit [Quasicategory X] in
/-- An end of the cylinder put on two sides of the triangle at one vertex. -/
theorem cylinderEnd_comp_whiskerLeft_δ {a b : Fin 3} {r r' : Fin 2}
    (h : a.succAbove r = b.succAbove r') :
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm r)) ≫
        B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) =
      lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm r')) ≫
        B ◁ SSet.stdSimplex.map (SimplexCategory.δ b) := by
  rw [lift_whiskerLeft, lift_whiskerLeft, const_comp, const_comp]
  exact congrArg (fun z => lift (𝟙 B) (SSet.const z)) (stdSimplex.ext _ _ fun _ => h)

/-- Invertible transformations over a base nerve that follow each other have a composite over
it. -/
theorem AreNaturallyEquivalentOver.trans_of_nerve {f g l : B ⟶ X}
    (hfg : AreNaturallyEquivalentOver π f g) (hgl : AreNaturallyEquivalentOver π g l) :
    AreNaturallyEquivalentOver π f l := by
  have := hfg.innerFibration
  obtain ⟨H, h₀, h₁, hπ, hH⟩ := hfg.exists_invertibleTransformation
  obtain ⟨K, k₀, k₁, kπ, hK⟩ := hgl.exists_invertibleTransformation
  have eβ : g ≫ π = f ≫ π := by rw [← h₁, Category.assoc, hπ, ι₁_fst_assoc]
  rw [eβ] at kπ
  obtain ⟨G, hG₀, hG₂, hGi, hGπ⟩ := exists_third_side (i := 1) (c := 2) (j := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) hK hH kπ hπ (fun Δ x =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ Δ) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x).symm)
  refine areNaturallyEquivalentOver_of_transformation _ ?_ ?_ (by simpa using hGπ) hGi
  · rw [← h₀, ← hG₂]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (G.app Δ) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · rw [← k₁, ← hG₀]
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (G.app Δ) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))

/-- Invertible transformations over a base nerve reverse over it. -/
theorem AreNaturallyEquivalentOver.symm_of_nerve {f g : B ⟶ X}
    (hfg : AreNaturallyEquivalentOver π f g) : AreNaturallyEquivalentOver π g f := by
  have := hfg.innerFibration
  obtain ⟨H, h₀, h₁, hπ, hH⟩ := hfg.exists_invertibleTransformation
  have eβ : g ≫ π = f ≫ π := by rw [← h₁, Category.assoc, hπ, ι₁_fst_assoc]
  obtain ⟨G, hG₀, hG₁, hGi, hGπ⟩ := exists_third_side (i := 2) (c := 1) (j := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) hH (isInvertibleTransformation_fst g) hπ
    ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) eβ)) (fun Δ x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x)
  refine areNaturallyEquivalentOver_of_transformation _ ?_ ?_
    (by rw [Category.assoc, hGπ, eβ]) hGi
  · rw [← show ι₀ ≫ fst B Δ[1] ≫ g = g by rw [ι₀_fst_assoc], ← hG₁, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  · rw [← h₀, ← hG₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)

end

end InfinityCat
