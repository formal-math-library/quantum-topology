/-
Families of vertices of a map of coCartesian fibrations lifted along an edge from its end.
-/
import Canon.Lemmas.InfinityCat.Descent.RightPush
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianFibration
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Families lifted along an edge from its end

Let `r : M ⟶ A` be an isofibration over a quasicategory `K` from a coCartesian fibration to one
that preserves coCartesian edges, and suppose that over every vertex of `K` it becomes a product
with a further quasicategory.  A family of vertical edges of `A` into the image of a section of
`M` lifts to one into the section whose second components are invertible, and the lift may be
prescribed on a simplicial subset (Lurie, *Higher topos theory*, 3.1.2.1, for Cartesian edges).

## Main results

* `FieldTheoryResults.DefectTriple.exists_lift_lastEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.LeftModulesCartesian InfinityCat.CartesianLifts

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The edge at a vertex of a cylinder, for the point. -/
theorem fst_comp_yonedaEquiv_symm_cylinderEdge {X : SSet.{u}}
    (G : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ X) (o : (Δ[0] : SSet.{u}) _⦋0⦌) :
    fst _ _ ≫ SSet.yonedaEquiv.symm (cylinderEdge G o) = G := by
  rw [cylinderEdge, Equiv.symm_apply_apply, ← Category.assoc,
    show fst Δ[1] (Δ[0] : SSet.{u}) ≫ lift (𝟙 _) (SSet.const o) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]

/-- **Lifting along an edge from its end.**  A family of vertical edges into the image of a section
lifts to one into the section with invertible second components, also relative to a given lift on
a simplicial subset. -/
theorem exists_lift_lastEdge {K A M : SSet.{u}} [Quasicategory K] {p : A ⟶ K} {r : M ⟶ A}
    (hr : InfinityCat.IsIsofibration r) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (r ≫ p))
    (hmap : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (N : K _⦋0⦌ → SSet.{u}) [∀ k, Quasicategory (N k)]
    (F : ∀ k, (fibre (r ≫ p) k : SSet.{u}) ⟶ N k)
    (hF : ∀ k, IsEquivalence (lift (fibreMap (p := r ≫ p) (q := p) r rfl k) (F k)))
    (D : K.Subcomplex) (y : K ⟶ M) (hy : y ≫ r ≫ p = 𝟙 K) (W : Δ[1] ⊗ K ⟶ A)
    (hW : W ≫ p = snd _ _) (hW₁ : endIncl 1 K ≫ W = y ≫ r)
    (H₀ : Δ[1] ⊗ (D : SSet.{u}) ⟶ M) (hH₀r : H₀ ≫ r = (Δ[1] : SSet.{u}) ◁ D.ι ≫ W)
    (hH₀₁ : endIncl 1 _ ≫ H₀ = D.ι ≫ y)
    (hinv : ∀ (k : (D : SSet.{u}) _⦋0⦌)
      (h : cylinderEdge H₀ k ∈ (fibre (r ≫ p) k.1).obj (op ⦋1⦌)),
      (N k.1).IsInvertibleEdge ((F k.1).app _ ⟨_, h⟩)) :
    ∃ L : Δ[1] ⊗ K ⟶ M, (Δ[1] : SSet.{u}) ◁ D.ι ≫ L = H₀ ∧ endIncl 1 K ≫ L = y ∧ L ≫ r = W ∧
      ∀ (k : K _⦋0⦌) (h : cylinderEdge L k ∈ (fibre (r ≫ p) k).obj (op ⦋1⦌)),
        (N k).IsInvertibleEdge ((F k).app _ ⟨_, h⟩) := by
  classical
  have := hp.1
  have := hq.1
  have : InnerFibration r := hr.2.2.1
  obtain ⟨t, ht₀, ht₁, hta⟩ := vertArrows.exists_lift (q := p) (f₀ := 𝟙 A) (f₁ := r)
    (endIncl 0 K ≫ W) y W (Category.comp_id _).symm hW₁
    (by rw [Category.id_comp, Category.assoc, hW, lift_snd, Category.comp_id])
  have hH₀p : H₀ ≫ r ≫ p = snd _ _ ≫ D.ι := by
    rw [reassoc_of% hH₀r, hW, whiskerLeft_snd]
  obtain ⟨m₀, hm₀₀, hm₀₁, hm₀a⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
    (endIncl 0 _ ≫ H₀) (D.ι ≫ y) H₀ (Category.comp_id _).symm
    (hH₀₁.trans (Category.comp_id _).symm)
    (by rw [Category.id_comp, Category.assoc, hH₀p, lift_snd_assoc, Category.id_comp])
  have hmt : m₀ ≫ arrowImage p r = D.ι ≫ t := by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀₀, Category.assoc, ht₀, hH₀r,
        endIncl_naturality_assoc]
    · rw [Category.assoc, arrowImage_π₁, hm₀₁, Category.assoc, ht₁]
    · rw [arrow_comp_arrowImage, hm₀a, vertArrows.arrow_comp, hta, hH₀r]
  let Good : K _⦋0⦌ → (vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) _⦋0⦌ → Prop := fun k z =>
    (arrowImage p r).app _ z = t.app _ k ∧ IsFinalOver (arrowImage p r) z ∧
      ∀ h : vertArrowEdge p r z ∈ (fibre (r ≫ p) k).obj (op ⦋1⦌),
        (N k).IsInvertibleEdge ((F k).app _ ⟨_, h⟩)
  have hgoodD : ∀ k : (D : SSet.{u}) _⦋0⦌, Good k.1 (m₀.app _ k) := fun k => by
    have hinvk : ∀ h : vertArrowEdge p r (m₀.app _ k) ∈ (fibre (r ≫ p) k.1).obj (op ⦋1⦌),
        (N k.1).IsInvertibleEdge ((F k.1).app _ ⟨_, h⟩) := by
      rw [vertArrowEdge_app, hm₀a]
      exact hinv k
    refine ⟨congrArg (fun φ => φ.app _ k) hmt, isFinalOver_arrowImage hr hp hq hmap _ ?_
      (hF k.1) hinvk, hinvk⟩
    exact congrArg (fun φ => φ.app _ k) (show m₀ ≫ vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M) ≫ r ≫ p =
      D.ι by rw [reassoc_of% hm₀₀, hH₀p, lift_snd_assoc, Category.id_comp])
  have hgood : ∀ k : K _⦋0⦌, ∃ z, Good k z := fun k => by
    have : Quasicategory (fibre p k : SSet.{u}) := quasicategory_fibre p k
    let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have he : cylinderEdge W k ∈ (fibre p k).obj (op ⦋1⦌) := by
      refine mem_fibre_of_app_eq (SimplexCategory.σ 0) ?_
      rw [← cylinderEdge_comp, hW, cylinderEdge, lift_snd]
      exact yonedaEquiv_const_one k
    have hyk : y.app _ k ∈ (fibre (r ≫ p) k).obj (op ⦋0⦌) := by
      rw [vertex_mem_fibre_iff]
      exact congrArg (fun φ => φ.app _ k) hy
    let e : Edge ((fibre p k : SSet.{u}).δ 1 ⟨_, he⟩)
        ((fibreMap (p := r ≫ p) (q := p) r rfl k).app _ ⟨_, hyk⟩) :=
      Edge.mk ⟨_, he⟩ rfl (Subtype.ext ((δ_zero_cylinderEdge W k).trans
        (congrArg (fun φ => φ.app _ k) hW₁)))
    obtain ⟨x', e', he', hi⟩ := (hF k).exists_edge_over (isIsofibration_fibreMap p r hr k) e
    let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ M :=
      fst _ _ ≫ SSet.yonedaEquiv.symm e'.edge ≫ (fibre (r ≫ p) k).ι
    have hH : ∀ i : Fin 2, endIncl i _ ≫ H =
        SSet.const ((SSet.yonedaEquiv.symm e'.edge ≫ (fibre (r ≫ p) k).ι).app _
          (stdSimplex.obj₀Equiv.symm i)) := fun i => by
      simp only [H, lift_fst_assoc, const_comp]
    obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift (q := r ≫ p) (f₀ := 𝟙 M) (f₁ := 𝟙 M)
      (endIncl 0 _ ≫ H) (endIncl 1 _ ≫ H) H (Category.comp_id _).symm (Category.comp_id _).symm
      (by simp only [H, Category.assoc, fibre_ι_comp, comp_const, Category.id_comp])
    have hz : vertArrowEdge p r (m.app _ o) = e'.edge.1 := by
      rw [vertArrowEdge_app, hma, cylinderEdge, lift_fst_assoc, Category.id_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hzi : ∀ h : vertArrowEdge p r (m.app _ o) ∈ (fibre (r ≫ p) k).obj (op ⦋1⦌),
        (N k).IsInvertibleEdge ((F k).app _ ⟨_, h⟩) := fun h => by
      rwa [show (⟨_, h⟩ : (fibre (r ≫ p) k : SSet.{u}) _⦋1⦌) = e'.edge from Subtype.ext hz]
    have hr' : H ≫ r = (Δ[1] : SSet.{u}) ◁ SSet.const k ≫ W := by
      rw [← fst_comp_yonedaEquiv_symm_cylinderEdge
        ((Δ[1] : SSet.{u}) ◁ SSet.const k ≫ W) o, cylinderEdge_whiskerLeft, SSet.const_app_vertex]
      simp only [H, Category.assoc]
      refine congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg Subtype.val he'
    have himage : m ≫ arrowImage p r = SSet.const k ≫ t := by
      refine vertArrows.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowImage_π₀, reassoc_of% hm₀, hr', ← endIncl_naturality_assoc,
          Category.assoc, ht₀]
      · rw [Category.assoc, arrowImage_π₁, hm₁, Category.assoc, ht₁, hH, const_comp]
        refine congrArg SSet.const ?_
        rw [NatTrans.comp_app_apply, yonedaEquiv_symm_app_one]
        exact congrArg Subtype.val e'.tgt_eq
      · rw [arrow_comp_arrowImage, hma, vertArrows.arrow_comp, hta, hr']
    refine ⟨m.app _ o, (congrArg (fun φ => φ.app _ o) himage).trans
      (congrArg (t.app _) (SSet.const_app_vertex _ _)), ?_, hzi⟩
    refine isFinalOver_arrowImage hr hp hq hmap _ ?_ (hF k) hzi
    exact (congrArg (fun φ => φ.app _ o) (show m ≫ vertArrows.π₀ (r ≫ p) (𝟙 M) (𝟙 M) ≫ r ≫ p =
      SSet.const k by rw [reassoc_of% hm₀, reassoc_of% hr', hW, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp])).trans (SSet.const_app_vertex _ _)
  -- glue with the given part
  let χ : K _⦋0⦌ → (vertArrows (r ≫ p) (𝟙 M) (𝟙 M)) _⦋0⦌ := fun k =>
    if h : k ∈ D.obj (op ⦋0⦌) then m₀.app _ ⟨k, h⟩ else (hgood k).choose
  have hχ : ∀ k, Good k (χ k) := fun k => by
    by_cases h : k ∈ D.obj (op ⦋0⦌)
    · simp only [χ, dif_pos h]; exact hgoodD ⟨k, h⟩
    · simp only [χ, dif_neg h]; exact (hgood k).choose_spec
  obtain ⟨g, hg⟩ := exists_hom_vertexSubcomplex χ
  obtain ⟨f, hfD, hfV⟩ := exists_desc_sup D (vertexSubcomplex K) m₀ g (fun Δ x hP hQ => by
    obtain ⟨v, hv⟩ := exists_eq_map_const (⟨x, hQ⟩ : (vertexSubcomplex K : SSet.{u}).obj Δ)
    obtain rfl : x = K.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op v := congrArg Subtype.val hv
    have hvD : v ∈ D.obj (op ⦋0⦌) := by
      have h := D.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op hP
      rwa [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (SimplexCategory.const ⦋0⦌ Δ.unop 0 ≫ SimplexCategory.const Δ.unop ⦋0⦌ 0)
          (𝟙 _), op_id, Functor.map_id_apply] at h
    refine (NatTrans.naturality_apply m₀ _ (⟨v, hvD⟩ : (D : SSet.{u}) _⦋0⦌)).trans
      (Eq.trans ?_ (NatTrans.naturality_apply g _ ⟨v, mem_vertexSubcomplex v⟩).symm)
    rw [hg, show χ v = m₀.app _ ⟨v, hvD⟩ from dif_pos hvD])
  have hfk : ∀ (k : K _⦋0⦌) (h), f.app _ ⟨k, h⟩ = χ k := fun k h =>
    (hfV _ k (mem_vertexSubcomplex k)).trans (hg k)
  obtain ⟨m, hmf, hmt'⟩ := IsFinalOver.exists_extension (π := arrowImage p r)
    (D ⊔ vertexSubcomplex K) (fun k => Or.inr (mem_vertexSubcomplex k)) f t
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
      change (arrowImage p r).app d (f.app d ⟨x, hx⟩) = t.app d x
      rcases id hx with hx' | hx'
      · rw [hfD d x hx']
        exact congrArg (fun φ => φ.app d ⟨x, hx'⟩) hmt
      · rw [hfV d x hx']
        obtain ⟨v, hv⟩ := exists_eq_map_const (⟨x, hx'⟩ : (vertexSubcomplex K : SSet.{u}).obj d)
        rw [hv]
        refine (congrArg ((arrowImage p r).app d) (NatTrans.naturality_apply g _ _)).trans ?_
        refine (NatTrans.naturality_apply (arrowImage p r) _ _).trans ?_
        rw [hg, (hχ v).1]
        exact (NatTrans.naturality_apply t _ v).symm.trans
          (congrArg (fun z => t.app d z) (congrArg Subtype.val hv).symm))
    (fun n b _ _ => (congrArg (IsFinalOver _) (hfk _ _)).mpr (hχ _).2.1)
  have hm : ∀ k, m.app _ k = χ k := fun k =>
    (congrArg (fun φ : ((D ⊔ vertexSubcomplex K : K.Subcomplex) : SSet.{u}) ⟶ _ =>
      φ.app _ ⟨k, Or.inr (mem_vertexSubcomplex k)⟩) hmf).trans (hfk k _)
  have hmD : D.ι ≫ m = m₀ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    exact (congrArg (fun φ : ((D ⊔ vertexSubcomplex K : K.Subcomplex) : SSet.{u}) ⟶ _ =>
      φ.app d ⟨x, Or.inl hx⟩) hmf).trans (hfD d x hx)
  refine ⟨vertArrows.arrow m, ?_, ?_, ?_, fun k h => ?_⟩
  · rw [← vertArrows.arrow_comp, hmD, hm₀a]
  · rw [vertArrows.endIncl_one_arrow, Category.comp_id, ← ht₁, ← hmt', Category.assoc,
      arrowImage_π₁]
  · rw [← arrow_comp_arrowImage, hmt', hta]
  · have e : cylinderEdge (vertArrows.arrow m) k = vertArrowEdge p r (χ k) := by
      rw [← hm k, vertArrowEdge_app]
    have h' : vertArrowEdge p r (χ k) ∈ (fibre (r ≫ p) k).obj (op ⦋1⦌) := by rwa [← e]
    rw [show (⟨_, h⟩ : (fibre (r ≫ p) k : SSet.{u}) _⦋1⦌) = ⟨_, h'⟩ from Subtype.ext e]
    exact (hχ k).2.2 _

end FieldTheoryResults.DefectTriple

end
