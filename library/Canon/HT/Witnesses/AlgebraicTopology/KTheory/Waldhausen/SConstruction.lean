import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.KTheory.Waldhausen.SConstruction

/-- Maps into a nerve agreeing on edges agree. -/
theorem nerve_hom_ext {D : Type u} [Category.{u} D] {Z : SSet.{u}} {f g : Z ⟶ nerve D}
    (h : ∀ x : Z _⦋1⦌, f.app _ x = g.app _ x) : f = g := by
  ext ⟨m⟩ x
  change f.app _ x = g.app _ x
  induction m using SimplexCategory.rec with | _ m
  obtain _ | m := m
  · have fac := SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1))
    have hx : x = Z.map (SimplexCategory.δ 0).op (Z.map (SimplexCategory.σ 0).op x) := by
      rw [← Functor.map_comp_apply, ← op_comp]; erw [fac]; simp
    rw [hx, NatTrans.naturality_apply f, NatTrans.naturality_apply g, h]
  · refine (Nerve.strictSegal D).spineInjective (Path.ext' fun i => ?_)
    change (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ x) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ x)
    rw [← NatTrans.naturality_apply f, ← NatTrans.naturality_apply g, h]

/-- An edge of `nerve D` from `x` to `y` is determined by its faces when `x ⟶ y` is a
subsingleton. -/
theorem nerve_edge_eq {D : Type u} [Category.{u} D] {x y : D} (hxy : ∀ f g : x ⟶ y, f = g)
    (e₁ e₂ : (nerve D) _⦋1⦌) (h₁ : (nerve D).δ 1 e₁ = nerveEquiv.symm x)
    (h₁' : (nerve D).δ 0 e₁ = nerveEquiv.symm y) (h₂ : (nerve D).δ 1 e₂ = nerveEquiv.symm x)
    (h₂' : (nerve D).δ 0 e₂ = nerveEquiv.symm y) : e₁ = e₂ :=
  congrArg Edge.edge (nerve.homEquiv.injective (a₁ := Edge.mk e₁ h₁ h₁')
    (a₂ := Edge.mk e₂ h₂ h₂') (hxy _ _))

/-- The projection of `homSpace X x y` to `X^{Δ¹}`. -/
def homSpaceFst (X : SSet.{u}) (x y : X _⦋0⦌) : homSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst _ _

theorem homSpaceFst_condition (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpaceFst X x y ≫ lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X) =
      (pullback.snd _ _ : homSpace X x y ⟶ Δ[0]) ≫ lift (const (X := Δ[0]) x) (const y) :=
  pullback.condition

/-- A family of paths in `homSpace X x y` starts at `x` and ends at `y`. -/
theorem homSpace_ends {X Z : SSet.{u}} {x y : X _⦋0⦌} (a : Z ⟶ homSpace X x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ uncurry (a ≫ homSpaceFst X x y) =
        const x ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ uncurry (a ≫ homSpaceFst X x y) =
        const y := by
  have e0 : homSpaceFst X x y ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X = const x := by
    have h := (reassoc_of% homSpaceFst_condition X x y) (CartesianMonoidalCategory.fst X X)
    exact h.trans ((Category.assoc _ _ _).trans (congrArg _ (lift_fst _ _)))
  have e1 : homSpaceFst X x y ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X = const y := by
    have h := (reassoc_of% homSpaceFst_condition X x y) (CartesianMonoidalCategory.snd X X)
    exact h.trans ((Category.assoc _ _ _).trans (congrArg _ (lift_snd _ _)))
  have key (v : (Δ[1] : SSet.{u}) _⦋0⦌) : lift (const v) (𝟙 Z) ≫ uncurry (a ≫ homSpaceFst X x y) =
      a ≫ homSpaceFst X x y ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    rw [uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp, ← Category.assoc,
      ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  rw [key, key, e0, e1, comp_const, comp_const]
  exact ⟨rfl, rfl⟩

/-- `U : Δ¹ ⊗ Z ⟶ X` constant at `c` on `{v} ⊗ Z` takes `(v, e)` to `c`. -/
theorem app_vertex {X Z : SSet.{u}} (U : Δ[1] ⊗ Z ⟶ X) (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (c : X _⦋0⦌) (hU : lift (const v) (𝟙 Z) ≫ U = const c) (e : Z _⦋0⦌) :
    U.app _ (show (Δ[1] : SSet.{u}) _⦋0⦌ × Z _⦋0⦌ from (v, e)) = c := by
  have h := congrArg (fun k => k.app (Opposite.op ⦋0⦌) e) hU
  have hv : (const v : Z ⟶ Δ[1]).app (Opposite.op ⦋0⦌) e = v := by
    ext i; fin_cases i; rfl
  have hc : (const c : Z ⟶ X).app (Opposite.op ⦋0⦌) e = c := by
    have e1 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := by
      ext i; fin_cases i; rfl
    simp [const_app, e1]
  refine Eq.trans ?_ (h.trans hc)
  change U.app _ (v, e) = U.app _ ((const v : Z ⟶ Δ[1]).app (Opposite.op ⦋0⦌) e, e)
  rw [hv]

/-- Maps into `homSpace (nerve D) x y` agree when `x ⟶ y` is a subsingleton. -/
theorem homSpace_nerve_hom_ext {D : Type u} [Category.{u} D] {x y : D}
    (hxy : ∀ f g : x ⟶ y, f = g) {Z : SSet.{u}}
    (a b : Z ⟶ homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) : a = b := by
  have hF : a ≫ homSpaceFst _ _ _ = b ≫ homSpaceFst _ _ _ := by
    apply uncurry_injective
    obtain ⟨a0, a1⟩ := homSpace_ends a
    obtain ⟨b0, b1⟩ := homSpace_ends b
    refine nerve_hom_ext fun p => ?_
    obtain ⟨t, e⟩ := p
    have mono : t 0 ≤ t 1 := (stdSimplex.asOrderHom t).monotone (Fin.zero_le 1)
    have cases : (t 0 = 0 ∧ t 1 = 0) ∨ (t 0 = 1 ∧ t 1 = 1) ∨ (t 0 = 0 ∧ t 1 = 1) := by
      revert mono; generalize t 0 = p; generalize t 1 = q; intro mono
      fin_cases p <;> fin_cases q <;> simp_all
    rcases cases with h | h | h
    · have ht : t = (const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[1]).app _ e := by
        ext i; fin_cases i
        · exact congrArg Fin.val h.1
        · exact congrArg Fin.val h.2
      rw [ht]
      exact congrArg (fun k => k.app (Opposite.op ⦋1⦌) e) (a0.trans b0.symm)
    · have ht : t = (const (stdSimplex.obj₀Equiv.symm 1) : Z ⟶ Δ[1]).app _ e := by
        ext i; fin_cases i
        · exact congrArg Fin.val h.1
        · exact congrArg Fin.val h.2
      rw [ht]
      exact congrArg (fun k => k.app (Opposite.op ⦋1⦌) e) (a1.trans b1.symm)
    · have d1 : (Δ[1] : SSet.{u}).δ 1 t = stdSimplex.obj₀Equiv.symm 0 := by
        ext i; fin_cases i; exact congrArg Fin.val h.1
      have d0 : (Δ[1] : SSet.{u}).δ 0 t = stdSimplex.obj₀Equiv.symm 1 := by
        ext i; fin_cases i; exact congrArg Fin.val h.2
      have face (U : Δ[1] ⊗ Z ⟶ nerve D) (k : Fin 2) :
          (nerve D).δ k (U.app _ (show (Δ[1] : SSet.{u}) _⦋1⦌ × Z _⦋1⦌ from (t, e))) =
            U.app _ (show (Δ[1] : SSet.{u}) _⦋0⦌ × Z _⦋0⦌ from
              ((Δ[1] : SSet.{u}).δ k t, Z.δ k e)) :=
        (NatTrans.naturality_apply U _ _).symm
      apply nerve_edge_eq hxy
      · rw [face, d1]; exact app_vertex _ _ _ a0 _
      · rw [face, d0]; exact app_vertex _ _ _ a1 _
      · rw [face, d1]; exact app_vertex _ _ _ b0 _
      · rw [face, d0]; exact app_vertex _ _ _ b1 _
  exact pullback.hom_ext hF (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An edge `e : x ⟶ y` of `Y` as a point of `Y^{Δ¹}`. -/
def edgeArrow {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) : Δ[0] ⟶ (ihom Δ[1]).obj Y :=
  curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e.edge)

/-- The point of `homSpace Y x y` given by an edge `e : x ⟶ y`. -/
def edgePoint {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) : Δ[0] ⟶ homSpace Y x y :=
  pullback.lift (edgeArrow e) (𝟙 _) (by
    have key (v : (Δ[1] : SSet.{u}) _⦋0⦌) : edgeArrow e ≫ lift (const v) (𝟙 _) ≫
        (ihom.ev Δ[1]).app Y = const ((yonedaEquiv.symm e.edge).app _ v) := by
      have h : lift (const v) (edgeArrow e) ≫ (ihom.ev Δ[1]).app Y =
          lift (const v) (𝟙 _) ≫ uncurry (edgeArrow e) := by
        rw [uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
      rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, h, edgeArrow, uncurry_curry,
        ← Category.assoc, lift_fst, const_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, key, Category.id_comp]
      congr 1
      refine (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => Y.map f.op e.edge) ?_).trans e.src_eq
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, key, Category.id_comp]
      congr 1
      refine (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => Y.map f.op e.edge) ?_).trans e.tgt_eq
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))

/-- A simplicial set with a point, any two maps into which agree, is contractible. -/
theorem trivialFibration_of_subterminal {Y : SSet.{u}} (hY : ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b)
    (p : Δ[0] ⟶ Y) : trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ => ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

/-- A zero object of `D` is a zero vertex of `nerve D`. -/
theorem isZeroVertex_nerve {D : Type u} [Category.{u} D] {z : D} (hz : IsZero z) :
    IsZeroVertex (nerve D) (nerveEquiv.symm z) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
    exact trivialFibration_of_subterminal
      (fun _ a b => homSpace_nerve_hom_ext (fun f g => hz.eq_of_src f g) a b)
      (edgePoint (nerve.edgeMk (hz.to_ w)))
  · obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
    exact trivialFibration_of_subterminal
      (fun _ a b => homSpace_nerve_hom_ext (fun f g => hz.eq_of_tgt f g) a b)
      (edgePoint (nerve.edgeMk (hz.from_ w)))

end HT.Witnesses.AlgebraicTopology.KTheory.Waldhausen.SConstruction
