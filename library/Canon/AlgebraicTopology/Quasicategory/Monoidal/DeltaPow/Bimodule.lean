import Canon.AlgebraicTopology.Quasicategory.Monoidal.DeltaPow.Algebra


universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed

noncomputable section

namespace SSet


theorem isCocartesianEdge_idMap {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

theorem isCocartesianEdge_whiskerRight {X S : SSet.{u}} (q : X ⟶ S) (Y : SSet.{u})
    (e : (X ⊗ Y : SSet.{u}) _⦋1⦌) (he : IsCocartesianEdge q e.1) :
    IsCocartesianEdge (q ▷ Y) e := by
  intro n σ τ hσ sq
  have sq₁ : CommSq (σ ≫ CartesianMonoidalCategory.fst X Y) Λ[n + 2, 0].ι q
      (τ ≫ CartesianMonoidalCategory.fst S Y) :=
    ⟨by rw [Category.assoc, ← CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
      sq.w, Category.assoc]⟩
  obtain ⟨⟨l⟩⟩ := he n _ _ (by rw [← hσ]; rfl) sq₁
  refine ⟨⟨CommSq.LiftStruct.mk
    (CartesianMonoidalCategory.lift l.l (τ ≫ CartesianMonoidalCategory.snd S Y)) ?_ ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, l.fac_left]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc, ← sq.w,
        Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, l.fac_right]
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.lift_snd]

theorem isInertDeltaPowOpEdge_const {n : ℕ} {X : SSet.{u}} (I : (nerveDeltaPowOp.{u} n) _⦋0⦌)
    (e : X _⦋1⦌) : IsInertDeltaPowOpEdge ((const (X := X) I).app _ e) := by
  intro k
  have h : ((const (X := X) I).app _ e).hom = 𝟙 _ := by
    change (I.map (homOfLE (by decide : (0 : Fin 1) ≤ 0))) = 𝟙 _
    rw [show homOfLE (by decide : (0 : Fin 1) ≤ 0) = 𝟙 (0 : Fin 1) from Subsingleton.elim _ _]
    exact I.map_id 0
  rw [h]
  refine ⟨0, ?_, ?_⟩
  · simp only [zero_add]
    exact le_of_eq rfl
  · ext i
    simp only [SimplexCategory.subinterval]
    exact (Nat.add_zero _).symm

theorem isDeltaPowInertEdge_of_mem_deltaPowOperadAlgebras {n : ℕ} {M N : SSet.{u}}
    {π : M ⟶ nerveDeltaPowOp.{u} n} {ρ : N ⟶ nerveDeltaPowOp.{u} n}
    {v : (relativeFunctorSpace π ρ) _⦋0⦌} (hv : v ∈ (deltaPowOperadAlgebras π ρ).obj (op ⦋0⦌))
    (e : M _⦋1⦌) (he : IsDeltaPowInertEdge π e) :
    IsDeltaPowInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  simp only [deltaPowOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
    Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  exact hB v hvB e he

theorem mem_algInternalHom_iff {O C : SSet.{u}} {π : O ⟶ deltaOpNerve.{u}} {n : ℕ}
    {p : C ⟶ nerveDeltaPowOp.{u} (n + 1)} (v : (algInternalHomTotal π p) _⦋0⦌) :
    v ∈ (algInternalHom π p).obj (op ⦋0⦌) ↔ ∀ e, IsPlanarInertEdge π e →
      IsDeltaPowInertEdge p ((homOfVertex
        ((pullback.fst ((ihom O).map p) (algInternalHomBase π n)).app _ v)).app _ e) := by
  constructor
  · intro hv
    simp only [algInternalHom, Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
      Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    exact hB v hvB
  · intro h
    have hle : Subcomplex.ofSimplex v ≤ algInternalHom π p := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp only [op_id, Functor.map_id_apply]
      exact h
    exact hle _ (Subcomplex.mem_ofSimplex_obj v)

theorem homOfVertex_pre_app {A A' D : SSet.{u}} (g : A' ⟶ A) (x : ((ihom A).obj D) _⦋0⦌) :
    homOfVertex (((pre g).app D).app _ x) = g ≫ homOfVertex x := by
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.comp_lift_assoc,
    Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ stdSimplex.isTerminalObj₀.from A)]


def algInternalHomTotalPrecomp {O O' C : SSet.{u}} {π : O ⟶ deltaOpNerve.{u}}
    {π' : O' ⟶ deltaOpNerve.{u}} (g : O' ⟶ O) (h : g ≫ π = π') {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    algInternalHomTotal π p ⟶ algInternalHomTotal π' p :=
  pullback.map _ _ _ _ ((pre g).app C) (𝟙 _) ((pre g).app _) ((pre g).naturality p).symm (by
    rw [Category.id_comp, algInternalHomBase, algInternalHomBase, curry_pre_app,
      ← comp_whiskerRight_assoc, h])

theorem homOfVertex_algInternalHomTotalPrecomp {O O' C : SSet.{u}} {π : O ⟶ deltaOpNerve.{u}}
    {π' : O' ⟶ deltaOpNerve.{u}} (g : O' ⟶ O) (h : g ≫ π = π') {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) (v : (algInternalHomTotal π p) _⦋0⦌) :
    homOfVertex ((pullback.fst ((ihom O').map p) (algInternalHomBase π' n)).app _
        ((algInternalHomTotalPrecomp g h p).app _ v)) =
      g ≫ homOfVertex ((pullback.fst ((ihom O).map p) (algInternalHomBase π n)).app _ v) := by
  have key : algInternalHomTotalPrecomp g h p ≫
      (pullback.fst ((ihom O').map p) (algInternalHomBase π' n) : algInternalHomTotal π' p ⟶ _) =
        (pullback.fst ((ihom O).map p) (algInternalHomBase π n) : algInternalHomTotal π p ⟶ _) ≫
          (pre g).app C :=
    pullback.lift_fst _ _ _
  have hv : (pullback.fst ((ihom O').map p) (algInternalHomBase π' n)).app _
      ((algInternalHomTotalPrecomp g h p).app _ v) =
        ((pre g).app C).app _ ((pullback.fst ((ihom O).map p) (algInternalHomBase π n)).app _ v) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) v) key
  rw [hv, homOfVertex_pre_app]

theorem algInternalHomTotalPrecomp_snd {O O' C : SSet.{u}} {π : O ⟶ deltaOpNerve.{u}}
    {π' : O' ⟶ deltaOpNerve.{u}} (g : O' ⟶ O) (h : g ≫ π = π') {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    algInternalHomTotalPrecomp g h p ≫
      (pullback.snd ((ihom O').map p) (algInternalHomBase π' n) : algInternalHomTotal π' p ⟶ _) =
        (pullback.snd ((ihom O).map p) (algInternalHomBase π n) : algInternalHomTotal π p ⟶ _) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

def algInternalHomPrecomp {O O' C : SSet.{u}} {π : O ⟶ deltaOpNerve.{u}}
    {π' : O' ⟶ deltaOpNerve.{u}} (g : O' ⟶ O) (h : g ≫ π = π')
    (hg : ∀ e, IsPlanarInertEdge π' e → IsPlanarInertEdge π (g.app _ e)) {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    (algInternalHom π p : SSet.{u}) ⟶ (algInternalHom π' p : SSet.{u}) :=
  Subcomplex.lift ((algInternalHom π p).ι ≫ algInternalHomTotalPrecomp g h p) (by
    refine le_sSup fun s hs => ?_
    obtain ⟨w, rfl⟩ := hs
    intro e he
    change IsDeltaPowInertEdge p ((homOfVertex
      ((pullback.fst ((ihom O').map p) (algInternalHomBase π' n)).app _
        ((algInternalHomTotalPrecomp g h p).app _ w.1))).app _ e)
    rw [homOfVertex_algInternalHomTotalPrecomp]
    exact (mem_algInternalHom_iff w.1).1 w.2 _ (hg e he))

theorem algInternalHomPrecomp_proj {O O' C : SSet.{u}} {π : O ⟶ deltaOpNerve.{u}}
    {π' : O' ⟶ deltaOpNerve.{u}} (g : O' ⟶ O) (h : g ≫ π = π')
    (hg : ∀ e, IsPlanarInertEdge π' e → IsPlanarInertEdge π (g.app _ e)) {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    algInternalHomPrecomp g h hg p ≫ algInternalHomProj π' p = algInternalHomProj π p := by
  have e1 : algInternalHomPrecomp g h hg p ≫ (algInternalHom π' p).ι =
      (algInternalHom π p).ι ≫ algInternalHomTotalPrecomp g h p := rfl
  calc algInternalHomPrecomp g h hg p ≫ algInternalHomProj π' p
      = (algInternalHomPrecomp g h hg p ≫ (algInternalHom π' p).ι) ≫
          (pullback.snd ((ihom O').map p) (algInternalHomBase π' n) :
            algInternalHomTotal π' p ⟶ _) := (Category.assoc _ _ _).symm
    _ = ((algInternalHom π p).ι ≫ algInternalHomTotalPrecomp g h p) ≫
          (pullback.snd ((ihom O').map p) (algInternalHomBase π' n) :
            algInternalHomTotal π' p ⟶ _) := by rw [e1]
    _ = algInternalHomProj π p := (Category.assoc _ _ _).trans
          (congrArg ((algInternalHom π p).ι ≫ ·) (algInternalHomTotalPrecomp_snd g h p))

abbrev tensorBimodules {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    (algInternalHomTotal bimodulePatternProj.{u} p).Subcomplex :=
  algInternalHom bimodulePatternProj p

abbrev tensorAssociativeAlgebras {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    (algInternalHomTotal (𝟙 deltaOpNerve.{u}) p).Subcomplex :=
  algInternalHom (𝟙 deltaOpNerve.{u}) p

def tensorBimodulesRestrict {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    (tensorBimodules p : SSet.{u}) ⟶
      pullback (algInternalHomProj (𝟙 deltaOpNerve.{u}) p)
        (algInternalHomProj (𝟙 deltaOpNerve.{u}) p) :=
  pullback.lift
    (algInternalHomPrecomp (bimoduleEndpoint 0) (bimoduleEndpoint_comp_proj 0)
      (isPlanarInertEdge_bimoduleEndpoint 0) p)
    (algInternalHomPrecomp (bimoduleEndpoint 1) (bimoduleEndpoint_comp_proj 1)
      (isPlanarInertEdge_bimoduleEndpoint 1) p)
    (by rw [algInternalHomPrecomp_proj, algInternalHomPrecomp_proj])


theorem relativeFunctorSpace.toHom_comp_proj {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0])
      (yonedaEquiv (curry (CartesianMonoidalCategory.fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

def deltaPowAlgebraSectionTotal {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1))
    (F : nerveDeltaPowOp.{u} (n + 1) ⟶ C) (hF : F ≫ p = 𝟙 _) :
    nerveDeltaPowOp.{u} n ⟶ algInternalHomTotal (𝟙 deltaOpNerve.{u}) p :=
  pullback.lift (curry (nerveDeltaPowOpJoin n ≫ F)) (𝟙 _) (by
    rw [← curry_natural_right, Category.assoc, hF, Category.comp_id, Category.id_comp,
      algInternalHomBase, MonoidalCategory.id_whiskerRight, Category.id_comp])

theorem homOfVertex_deltaPowAlgebraSectionTotal {C : SSet.{u}} {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) (F : nerveDeltaPowOp.{u} (n + 1) ⟶ C)
    (hF : F ≫ p = 𝟙 _) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    homOfVertex ((pullback.fst ((ihom deltaOpNerve.{u}).map p)
        (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _
          ((deltaPowAlgebraSectionTotal p F hF).app _ I)) =
      CartesianMonoidalCategory.lift (𝟙 _) (const I) ≫ nerveDeltaPowOpJoin n ≫ F := by
  have key : deltaPowAlgebraSectionTotal p F hF ≫
      (pullback.fst ((ihom deltaOpNerve.{u}).map p) (algInternalHomBase (𝟙 deltaOpNerve.{u}) n) :
        algInternalHomTotal (𝟙 deltaOpNerve.{u}) p ⟶ _) = curry (nerveDeltaPowOpJoin n ≫ F) :=
    pullback.lift_fst _ _ _
  have hv : (pullback.fst ((ihom deltaOpNerve.{u}).map p)
      (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _
        ((deltaPowAlgebraSectionTotal p F hF).app _ I) =
      (curry (nerveDeltaPowOpJoin n ≫ F)).app _ I :=
    congrArg (fun φ => φ.app (op ⦋0⦌) I) key
  have hl : CartesianMonoidalCategory.lift (𝟙 deltaOpNerve.{u})
      (stdSimplex.isTerminalObj₀.from deltaOpNerve.{u}) ≫
        (deltaOpNerve.{u} ◁ yonedaEquiv.symm I) =
      CartesianMonoidalCategory.lift (𝟙 _) (const I) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [yonedaEquiv_symm_zero]
  rw [hv, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, hl]

def deltaPowAlgebraSection {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1))
    (A : (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) p : SSet.{u}) _⦋0⦌) :
    nerveDeltaPowOp.{u} n ⟶ (tensorAssociativeAlgebras p : SSet.{u}) :=
  Subcomplex.lift (deltaPowAlgebraSectionTotal p (relativeFunctorSpace.toHom A.1)
    (relativeFunctorSpace.toHom_comp_proj A.1)) (by
    refine le_sSup fun s hs => ?_
    obtain ⟨I, rfl⟩ := hs
    intro e he
    rw [homOfVertex_deltaPowAlgebraSectionTotal]
    refine isDeltaPowInertEdge_of_mem_deltaPowOperadAlgebras A.2 _ ⟨?_, isCocartesianEdge_idMap _⟩
    exact (isInertDeltaPowOpEdge_iff_head_tail _).2 ⟨he.1, isInertDeltaPowOpEdge_const I e⟩)

theorem deltaPowAlgebraSection_proj {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1))
    (A : (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) p : SSet.{u}) _⦋0⦌) :
    deltaPowAlgebraSection p A ≫ algInternalHomProj (𝟙 deltaOpNerve.{u}) p = 𝟙 _ := by
  have e1 : deltaPowAlgebraSection p A ≫ (algInternalHom (𝟙 deltaOpNerve.{u}) p).ι =
      deltaPowAlgebraSectionTotal p (relativeFunctorSpace.toHom A.1)
        (relativeFunctorSpace.toHom_comp_proj A.1) := rfl
  have e2 : deltaPowAlgebraSectionTotal p (relativeFunctorSpace.toHom A.1)
      (relativeFunctorSpace.toHom_comp_proj A.1) ≫
        (pullback.snd ((ihom deltaOpNerve.{u}).map p) (algInternalHomBase (𝟙 deltaOpNerve.{u}) n) :
          algInternalHomTotal (𝟙 deltaOpNerve.{u}) p ⟶ _) = 𝟙 _ :=
    pullback.lift_snd _ _ _
  calc deltaPowAlgebraSection p A ≫ algInternalHomProj (𝟙 deltaOpNerve.{u}) p
      = (deltaPowAlgebraSection p A ≫ (algInternalHom (𝟙 deltaOpNerve.{u}) p).ι) ≫
          (pullback.snd ((ihom deltaOpNerve.{u}).map p)
            (algInternalHomBase (𝟙 deltaOpNerve.{u}) n) :
              algInternalHomTotal (𝟙 deltaOpNerve.{u}) p ⟶ _) := (Category.assoc _ _ _).symm
    _ = 𝟙 _ := by rw [e1, e2]


abbrev tensorBimodulesOver {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1))
    (A B : (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) p : SSet.{u}) _⦋0⦌) :
    SSet.{u} :=
  pullback (tensorBimodulesRestrict p)
    (pullback.lift (deltaPowAlgebraSection p A) (deltaPowAlgebraSection p B)
      (by rw [deltaPowAlgebraSection_proj, deltaPowAlgebraSection_proj]))

def tensorBimodulesOverProj {C : SSet.{u}} {n : ℕ} (p : C ⟶ nerveDeltaPowOp.{u} (n + 1))
    (A B : (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) p : SSet.{u}) _⦋0⦌) :
    tensorBimodulesOver p A B ⟶ nerveDeltaPowOp.{u} n :=
  pullback.snd _ _

end SSet
