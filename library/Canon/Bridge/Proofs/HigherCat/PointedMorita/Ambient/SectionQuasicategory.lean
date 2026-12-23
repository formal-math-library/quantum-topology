import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Quasicategories of sections of relative nerves

The sections of a diagram of quasicategories over `X` times a simplex form a quasicategory, as do
those which have a given property at every vertex of the simplex. An edge in either is an
equivalence exactly when its values at the vertices of `X` are.

## Main definitions

* `Canon.NerveSection.sectionSpace`, `Canon.NerveSection.sectionPart`

## Main results

* `Canon.NerveSection.quasicategory_sectionSpace`
* `Canon.NerveSection.quasicategory_sectionPart`
* `Canon.NerveSection.isEquivalenceEdge_sectionSpace_iff`
* `Canon.NerveSection.isEquivalenceEdge_sectionPart_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A map out of the product of a boundary inclusion with an inner horn inclusion into a
quasicategory extends to the product of the simplices. -/
theorem exists_extension_innerHorn_cell {S : SSet.{u}} [SSet.Quasicategory S] {m n : ℕ}
    {i : Fin (n + 3)} (h₀ : 0 < i) (hn : i < Fin.last (n + 2))
    (f : SSet.uliftFunctor.{u, 0}.obj ((∂Δ[m].unionProd Λ[n + 2, i] :
      ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 2] : SSet.{0})).Subcomplex) : SSet.{0}) ⟶ S) :
    ∃ g, SSet.uliftFunctor.{u, 0}.map (∂Δ[m].unionProd Λ[n + 2, i] :
      ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 2] : SSet.{0})).Subcomplex).ι ≫ g = f := by
  let D := (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd
    (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  let S₀ : ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 2] : SSet.{0})).Subcomplex := ∂Δ[m].unionProd Λ[n + 2, i]
  let low : ∀ {k : SimplexCategoryᵒᵖ}, (D : SSet.{u}).obj k →
      (SSet.uliftFunctor.{u, 0}.obj (S₀ : SSet.{0})).obj k := fun z ↦
    ⟨⟨(stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1.1),
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1.2)),
      z.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩⟩⟩
  let f' : (D : SSet.{u}) ⟶ S :=
    { app := fun k ↦ ↾fun z ↦ f.app k (low z)
      naturality := fun k k' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        NatTrans.naturality_apply f g (low z) }
  have hD : innerAnodyneExtensions.{u} D.ι :=
    innerAnodyneExtensions_unionProd_ι _ _ (innerAnodyneExtensions.horn_ι h₀ hn)
  have sq : CommSq f' D.ι (Limits.terminal.from S) (Limits.terminal.from _) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  have := hD (Limits.terminal.from S) (by rw [← innerFibration_iff]; infer_instance)
  let up : ∀ {k : SimplexCategoryᵒᵖ}, ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 2] : SSet.{0})).obj k →
      ((Δ[m] : SSet.{u}) ⊗ (Δ[n + 2] : SSet.{u})).obj k := fun z ↦
    (stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))
  refine ⟨{ app := fun k ↦ ↾fun z ↦ sq.lift.app k (up z.down)
            naturality := fun k k' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
              NatTrans.naturality_apply sq.lift g (up z.down) }, ?_⟩
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨z⟩ ↦ ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left k)
    (⟨up z.1, z.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩⟩ :
      (D : SSet.{u}).obj k)

/-- In a Kan complex every edge is an equivalence. -/
theorem isEquivalenceEdge_of_kanComplex {S : SSet.{u}} [SSet.KanComplex S] (e : S _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  let x := S.δ 1 e
  let y := S.δ 0 e
  obtain ⟨s, hs₂, hs₁⟩ : ∃ s : S _⦋2⦌, S.δ 2 s = e ∧ S.δ 1 s = S.σ 0 x := by
    let f : ∀ (j : Fin 3), j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ S) := fun j _ ↦
      if j = 1 then SSet.yonedaEquiv.symm (S.σ 0 x) else SSet.yonedaEquiv.symm e
    have hf : SSet.horn.IsCompatible f := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp [f] at hj hk hjk ⊢
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm (S.δ_comp_σ_succ_apply (i := 0) x)
    obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
    have hs : ∀ j hj, S.δ j (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (f j hj) := fun j hj ↦ by
      rw [← hφ j hj, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact ⟨SSet.yonedaEquiv φ, by simpa [f] using hs 2 (by decide),
      by simpa [f] using hs 1 (by decide)⟩
  obtain ⟨t, ht₀, ht₁⟩ : ∃ t : S _⦋2⦌, S.δ 0 t = e ∧ S.δ 1 t = S.σ 0 y := by
    let f : ∀ (j : Fin 3), j ≠ 2 → ((Δ[1] : SSet.{u}) ⟶ S) := fun j _ ↦
      if j = 1 then SSet.yonedaEquiv.symm (S.σ 0 y) else SSet.yonedaEquiv.symm e
    have hf : SSet.horn.IsCompatible f := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp [f] at hj hk hjk ⊢
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm (S.δ_comp_σ_self_apply (i := 0) y).symm
    obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
    have hs : ∀ j hj, S.δ j (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (f j hj) := fun j hj ↦ by
      rw [← hφ j hj, SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact ⟨SSet.yonedaEquiv φ, by simpa [f] using hs 0 (by decide),
      by simpa [f] using hs 1 (by decide)⟩
  exact hs₂ ▸ isEquivalenceEdge_of_triangles s t (hs₂.trans ht₀.symm)
    (hs₁ ▸ isEquivalenceEdge_σ x) (ht₁ ▸ isEquivalenceEdge_σ y)

end SSet

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G H : I ⥤ SSet.{u}}

variable (p F) in
/-- The simplicial set of sections over the products of `X` with simplices. -/
def sectionSpace : SSet.{u} where
  obj q := NerveSection (fst X (SSet.stdSimplex.obj q.unop) ≫ p) F
  map h := ↾fun t ↦ t.along (SSet.stdSimplex.map h.unop)
  map_id q := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    refine NerveSection.ext (funext fun k ↦
      funext fun x ↦ eq_of_heq (app_congr_heq t (Prod.ext rfl ?_)))
    exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.2))
  map_comp h h' := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    refine NerveSection.ext (funext fun k ↦
      funext fun x ↦ eq_of_heq (app_congr_heq t (Prod.ext rfl ?_)))
    exact SSet.stdSimplex.objEquiv.injective
      (Category.assoc (SSet.stdSimplex.objEquiv x.2) h'.unop h.unop).symm

/-- A map of diagrams gives a map of spaces of sections. -/
def pushSpace (φ : F ⟶ G) : sectionSpace p F ⟶ sectionSpace p G where
  app _ := ↾fun t ↦ t.push φ

/-- The inclusion of families, whose edges at the vertices of `X` are equivalences, into all
sections. -/
def familyIncl (P : NerveSection p F → Prop) : familySpace p F P ⟶ sectionSpace p F where
  app _ := ↾fun t ↦ t.1

section

variable {q : SimplexCategory} {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex}
  (f : (Q : SSet.{u}) ⟶ sectionSpace p F)

/-- The section on the product of `X` with a subcomplex of a simplex given by a map into the space
of sections. -/
def uncurrySpace : NerveSection (fst X (lowerSubcomplex Q : SSet.{0}) ≫ p) F where
  app {k} x := (f.app k (raiseSimplex x.2)).app
    ((x.1, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) :
      (X ⊗ SSet.stdSimplex.obj k.unop).obj k)
  compat {k k'} g x := by
    let y : (X ⊗ SSet.stdSimplex.obj k.unop).obj k :=
      (x.1, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
    refine Eq.trans (congrArg ((F.map _).app k') (eq_of_heq ?_))
      ((f.app k (raiseSimplex x.2)).compat g y)
    show HEq ((f.app k' ((Q : SSet.{u}).map g (raiseSimplex x.2))).app _) _
    rw [NatTrans.naturality_apply f g (raiseSimplex x.2)]
    exact app_congr_heq (f.app k (raiseSimplex x.2)) (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
        (Category.comp_id g.unop).symm)))

/-- A map into the space of sections is recovered from its section. -/
theorem app_eq_uncurrySpace {k l : SimplexCategoryᵒᵖ} (b : (lowerSubcomplex Q : SSet.{0}).obj k)
    (x : X.obj l) (θ : l.unop ⟶ k.unop) :
    (f.app k (raiseSimplex b)).app
        ((x, SSet.stdSimplex.objEquiv.symm θ) : (X ⊗ SSet.stdSimplex.obj k.unop).obj l) =
      (uncurrySpace f).app
        ((x, (lowerSubcomplex Q : SSet.{0}).map θ.op b) :
          (X ⊗ (lowerSubcomplex Q : SSet.{0})).obj l) := by
  refine eq_of_heq ?_
  show HEq _ ((f.app l ((Q : SSet.{u}).map θ.op (raiseSimplex b))).app _)
  rw [NatTrans.naturality_apply f θ.op (raiseSimplex b)]
  exact app_congr_heq (f.app k (raiseSimplex b)) (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp _).symm))

/-- A simplex of sections restricts to a map on a subcomplex as soon as it does so on sections. -/
theorem ι_comp_yonedaEquiv_symm (t : NerveSection (fst X (SSet.stdSimplex.obj q) ≫ p) F)
    (ht : ∀ {k} (x : X.obj k) (b : (lowerSubcomplex Q : SSet.{0}).obj k),
      t.app ((x, b.1) : (X ⊗ SSet.stdSimplex.obj q).obj k) =
        (uncurrySpace f).app ((x, b) : (X ⊗ (lowerSubcomplex Q : SSet.{0})).obj k)) :
    Q.ι ≫ SSet.yonedaEquiv.symm (show (sectionSpace p F).obj (op q) from t) = f := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
  refine NerveSection.ext (funext fun l ↦ funext fun x ↦ ?_)
  obtain ⟨x, θ⟩ := x
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
  exact (ht x _).trans (app_eq_uncurrySpace f
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv b.1), b.2⟩ x θ).symm

end

/-- The sections of a diagram of quasicategories form a quasicategory. -/
theorem quasicategory_sectionSpace (hF : ∀ c, SSet.Quasicategory (F.obj c)) :
    SSet.Quasicategory (sectionSpace p F) where
  hornFilling' n i f h₀ hn := by
    let K : (Δ[n + 2] : SSet.{0}).Subcomplex := Λ[n + 2, i]
    let φ : (((⊥ : X.Subcomplex).unionProd K) : SSet) ⟶
        X ⊗ (lowerSubcomplex (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex) : SSet.{0}) :=
      lift (SSet.Subcomplex.ι _ ≫ fst _ _) (SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ snd _ _) (by
        rintro k _ ⟨z, rfl⟩
        exact z.2.elim (fun h ↦ h.2) fun h ↦ h.1.elim))
    let s : NerveSection (((⊥ : X.Subcomplex).unionProd K).ι ≫ fst X (Δ[n + 2] : SSet.{0}) ≫ p) F :=
      (uncurrySpace f).pullback φ
    obtain ⟨t, ht, -⟩ := exists_extension_cells_of_map s (fun _ _ ↦ True) fun m x _ _ g _ ↦ by
      have := hF (chain p x).right
      obtain ⟨g', hg'⟩ := SSet.exists_extension_innerHorn_cell h₀ hn g
      exact ⟨g', hg', trivial⟩
    exact ⟨_, (ι_comp_yonedaEquiv_symm f t fun x b ↦
      ht ⟨(x, b.1), Or.inl ⟨trivial, b.2⟩⟩).symm⟩

variable (p F) in
/-- The sections with a property at every vertex of the simplex. -/
def sectionPart (P : NerveSection p F → Prop) : (sectionSpace p F).Subcomplex :=
  (sectionSpace p F).fullSubcomplex_o fun v ↦ P (v.atParam (SSet.stdSimplex.obj₀Equiv.symm 0))

/-- The sections over a simplex with the property at every vertex, spelled out. -/
theorem mem_sectionPart_iff {P : NerveSection p F → Prop} {q : SimplexCategoryᵒᵖ}
    {t : (sectionSpace p F).obj q} :
    t ∈ (sectionPart p F P).obj q ↔
      ∀ b : (SSet.stdSimplex.{0}.obj q.unop) _⦋0⦌, P (atParam t b) := by
  have key : ∀ i : Fin (q.unop.len + 1),
      atParam ((sectionSpace p F).map (SimplexCategory.const ⦋0⦌ q.unop i).op t)
        (SSet.stdSimplex.obj₀Equiv.symm 0) = atParam t (SSet.stdSimplex.obj₀Equiv.symm i) :=
    fun i ↦ NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq t
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))))
  refine ⟨fun h b ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
    exact key i ▸ h i
  · show P _
    rw [key i]
    exact h _

/-- The sections with a property at the vertices form a quasicategory. -/
theorem quasicategory_sectionPart (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (P : NerveSection p F → Prop) : SSet.Quasicategory (sectionPart p F P : SSet.{u}) :=
  have := quasicategory_sectionSpace (p := p) hF
  SSet.quasicategory_fullSubcomplex _

/-- The edge at a vertex of `X` of an edge of sections. -/
abbrev vertexEdge (t : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F) (x : X _⦋0⦌) :=
  t.app (m := op ⦋1⦌)
    ((X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
      (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌)

/-- The values of sections at a vertex of `X`. -/
def evalSpace (x : X _⦋0⦌) : sectionSpace p F ⟶ F.obj (chain p x).right where
  app k := ↾fun s ↦ (F.map (lastHom p (SimplexCategory.const k.unop ⦋0⦌ 0).op x)).app k
    (s.app ((X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op x,
      SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) : (X ⊗ SSet.stdSimplex.obj k.unop).obj k))
  naturality k k' g := by
    refine ConcreteCategory.hom_ext _ _ fun (s : NerveSection _ F) ↦ ?_
    let q := fst X (SSet.stdSimplex.obj k.unop) ≫ p
    let z : (X ⊗ SSet.stdSimplex.obj k.unop).obj k :=
      (X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op x, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
    have hz : ((X.map (SimplexCategory.const k'.unop ⦋0⦌ 0).op x,
        (SSet.stdSimplex.map g.unop).app k' (SSet.stdSimplex.objEquiv.symm (𝟙 k'.unop))) :
        (X ⊗ SSet.stdSimplex.obj k.unop).obj k') = (X ⊗ SSet.stdSimplex.obj k.unop).map g z :=
      Prod.ext ((congrArg (fun l ↦ X.map l x) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans
        (X.map_comp_apply (SimplexCategory.const k.unop ⦋0⦌ 0).op g x))
        (SSet.stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
          (Category.comp_id g.unop).symm))
    have key : ∀ (y : (X ⊗ SSet.stdSimplex.obj k.unop).obj k')
        (hy : y = (X ⊗ SSet.stdSimplex.obj k.unop).map g z)
        (a : (chain q y).right ⟶ (chain p x).right),
        a = eqToHom (congrArg (fun w ↦ (chain q w).right) hy) ≫ lastHom q g z ≫
          lastHom p (SimplexCategory.const k.unop ⦋0⦌ 0).op x →
        (F.map a).app k' (s.app y) =
          (F.obj _).map g ((F.map (lastHom p (SimplexCategory.const k.unop ⦋0⦌ 0).op x)).app k
            (s.app z)) := by
      rintro y rfl a rfl
      rw [eqToHom_refl, Category.id_comp]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) k') _).trans
        ((congrArg ((F.map _).app k') (s.compat g z)).trans
          (NatTrans.naturality_apply (F.map _) g _))
    refine key _ hz _ ?_
    let c := (SimplexCategory.const k.unop ⦋0⦌ 0).op
    have h := lastHom_comp p c g x
    have hc : (SimplexCategory.const k'.unop ⦋0⦌ 0).op = c ≫ g :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    have hq : lastHom q g z = eqToHom (congrArg (fun w ↦ (chain p w).right) rfl) ≫
        lastHom p g (X.map c x) := (eqToHom_trans_assoc _ _ _).symm
    have hl : ∀ {l : op ⦋0⦌ ⟶ k'} (e : l = c ≫ g),
        lastHom p l x = eqToHom (congrArg (fun l ↦ (chain p (X.map l x)).right) e) ≫
          lastHom p (c ≫ g) x := by
      rintro l rfl
      exact (Category.id_comp _).symm
    refine (hl hc).trans (Eq.trans ?_ (congrArg (eqToHom _ ≫ ·)
      ((((congrArg (· ≫ lastHom p c x) hq).trans (Category.assoc _ _ _)).trans
        (congrArg (eqToHom _ ≫ ·) h)).trans (eqToHom_trans_assoc _ _ _)).symm))
    exact (eqToHom_trans_assoc _ _ _).symm

/-- An edge of sections is an equivalence exactly when its values at the vertices of `X` are. -/
theorem isEquivalenceEdge_sectionSpace_iff (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (t : (sectionSpace p F) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' t) ↔
      ∀ x, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (vertexEdge t x)) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · let c := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    have hr : (chain p (X.map c x)).right = (chain p x).right := (right_chain_map p c x).trans
      (congrArg (chain p x).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0)))
    have hl : lastHom p c x = eqToHom hr := by
      have key : ∀ (i : Fin 1) (e : (chain p x).obj i = (chain p x).right),
          (chain p x).map (homOfLE (Fin.le_last i)) = eqToHom e := fun i e ↦ by
        obtain rfl := Subsingleton.elim i (Fin.last 0)
        exact (chain p x).map_id _
      unfold lastHom
      erw [key _ (congrArg (chain p x).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0))),
        eqToHom_trans]
    refine SSet.isEquivalenceEdge_of_map_eqToHom hr _ ?_
    rw [← hl]
    exact SSet.isEquivalenceEdge_mk'_app h (evalSpace x)
  · have hK : SSet.KanComplex (familySpace p F fun _ ↦ True) :=
      kanComplex_familySpace hF fun _ _ _ _ _ ↦ trivial
    have ht : IsFamily (fun _ ↦ True) t := ⟨fun _ ↦ trivial, fun ⟨e₁, e₂⟩ ⟨a, ha⟩ ↦ by
      obtain rfl : e₁ = _ := ha
      rcases interval_edge_cases e₂ with rfl | ⟨i, rfl⟩
      · exact h a
      · exact isEquivalenceEdge_app_degenerate t
          ((a, SSet.stdSimplex.const 1 i _) : (X ⊗ (Δ[1] : SSet.{0})) _⦋0⦌)⟩
    exact SSet.isEquivalenceEdge_mk'_app
      (e := (⟨t, ht⟩ : (familySpace p F fun _ ↦ True) _⦋1⦌))
      (SSet.isEquivalenceEdge_of_kanComplex _) (familyIncl fun _ ↦ True)

/-- An edge of sections with a property is an equivalence exactly when its values at the vertices
of `X` are. -/
theorem isEquivalenceEdge_sectionPart_iff (hF : ∀ c, SSet.Quasicategory (F.obj c))
    {P : NerveSection p F → Prop} (t : (sectionPart p F P : SSet.{u}) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' t) ↔
      ∀ x, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (vertexEdge t.1 x)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (isEquivalenceEdge_sectionSpace_iff hF t.1).1
      (SSet.isEquivalenceEdge_mk'_app h (sectionPart p F P).ι)
  · exact SSet.isEquivalenceEdge_fullSubcomplex _ (SSet.isEquivalenceEdge_of_edge_eq rfl
      ((isEquivalenceEdge_sectionSpace_iff hF t.1).2 h))

end Canon.NerveSection
