/-
Homotopy monomorphisms of Kan complexes.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CartesianSquares
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Homotopy monomorphisms of Kan complexes

A map `f : A ⟶ B` of Kan complexes is a homotopy monomorphism when the square with two identities
and two copies of `f` is a homotopy pullback square.  Weak equivalences and inclusions of
components are ones, they compose and they are kept by homotopy fibre products.  Two points of a
homotopy fibre of one are joined by an edge, so paths downstairs lift along compatible Kan
fibrations with prescribed ends.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_comp`
* `HigherCat.Bridge.isHomotopyPullback_diag_hoPullback_map`
* `HigherCat.Bridge.exists_lift_path`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

variable {A B C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]

omit [SSet.KanComplex A] in
/-- A weak equivalence is a homotopy monomorphism. -/
theorem isHomotopyPullback_diag_of_isWeakEquivalence {f : A ⟶ B} (hf : IsWeakEquivalence f) :
    IsHomotopyPullback (𝟙 A) (𝟙 A) f f :=
  (isHomotopyPullback_iff_of_isWeakEquivalence hf hf hf (isWeakEquivalence_id B) (by simp)
    (by simp) (by simp) (by simp) rfl rfl).2 (isHomotopyPullback_id_left (𝟙 B))

omit [SSet.KanComplex A] [SSet.KanComplex B] in
/-- Homotopy monomorphisms are invariant under weak equivalences of maps. -/
theorem isHomotopyPullback_diag_iff_of_isWeakEquivalence {A' B' : SSet.{u}} {f : A ⟶ B}
    {f' : A' ⟶ B'} {α : A ⟶ A'} {γ : B ⟶ B'} (hα : IsWeakEquivalence α)
    (hγ : IsWeakEquivalence γ) (w : f ≫ γ = α ≫ f') :
    IsHomotopyPullback (𝟙 A) (𝟙 A) f f ↔ IsHomotopyPullback (𝟙 A') (𝟙 A') f' f' :=
  isHomotopyPullback_iff_of_isWeakEquivalence hα hα hα hγ (by simp) (by simp) w w rfl rfl

/-- A Kan fibration which is a monomorphism is a homotopy monomorphism. -/
theorem isHomotopyPullback_diag_of_mono (f : A ⟶ B) [Mono f] [Fibration f] :
    IsHomotopyPullback (𝟙 A) (𝟙 A) f f :=
  .of_isWeakEquivalence_lift rfl
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (IsKernelPair.id_of_mono f : IsPullback (𝟙 A) (𝟙 A) f f))

/-- Homotopy monomorphisms compose. -/
theorem isHomotopyPullback_diag_comp [SSet.KanComplex C] {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsHomotopyPullback (𝟙 A) (𝟙 A) f f) (hg : IsHomotopyPullback (𝟙 B) (𝟙 B) g g) :
    IsHomotopyPullback (𝟙 A) (𝟙 A) (f ≫ g) (f ≫ g) := by
  have := kanComplex_hoPullback g g
  have := kanComplex_hoPullback g (f ≫ g)
  have := fibration_hoPullback_snd g g
  have := fibration_hoPullback_fst g (f ≫ g)
  -- the points `b` with a path from `g b` to the image of a point `x`
  let uA : A ⟶ hoPullback g (f ≫ g) := hoPullback.lift (a := f) (b := 𝟙 A) (by simp)
  have sq := isPullback_hoPullback_map_snd f g g
  have huA : IsWeakEquivalence uA := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq) ?_
    have hmap : IsWeakEquivalence (hoPullback.map (f := 𝟙 B) (g := f) (f' := hoPullback.snd g g)
        (g' := f) (hoPullback.lift hg.w) (𝟙 A) (𝟙 B) (by simp [hoPullback.lift_snd]) (by simp)) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hg.isWeakEquivalence_lift
        (isWeakEquivalence_id A) (isWeakEquivalence_id B) _ _
    convert (isWeakEquivalence_hoPullback_lift_id_left f).comp hmap using 1
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    refine hoPullback.lift_congr _ ?_ ((hoPullback.lift_snd _).trans (Category.comp_id _).symm)
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ rfl (Category.id_comp _)
  refine .of_isWeakEquivalence_lift rfl (IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (isPullback_hoPullback_map_fst f g (f ≫ g))) ?_)
  have hmap : IsWeakEquivalence (hoPullback.map (f := f) (g := f)
      (f' := hoPullback.fst g (f ≫ g)) (g' := f) uA (𝟙 A) (𝟙 B) (by simp [uA]) (by simp)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence huA (isWeakEquivalence_id A)
      (isWeakEquivalence_id B) _ _
  convert hf.isWeakEquivalence_lift.comp hmap using 1
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ((hoPullback.lift_fst _).trans (Category.comp_id _).symm)
  simp only [uA, hoPullback.lift_map, hoPullback.comp_lift]

/-- Homotopy fibre products keep homotopy monomorphisms. -/
theorem isHomotopyPullback_diag_hoPullback_map {X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {α : X ⟶ X'}
    {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
    (hα : IsHomotopyPullback (𝟙 X) (𝟙 X) α α) (hβ : IsHomotopyPullback (𝟙 Y) (𝟙 Y) β β)
    (hγ : IsHomotopyPullback (𝟙 Z) (𝟙 Z) γ γ) :
    IsHomotopyPullback (𝟙 (hoPullback f g)) (𝟙 (hoPullback f g))
      (hoPullback.map α β γ hf hg) (hoPullback.map α β γ hf hg) := by
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f' g'
  refine .of_isWeakEquivalence_lift rfl ?_
  have h := isWeakEquivalence_lift_hoPullback_map (f := f) (g := g) (f₁ := f) (g₁ := g)
    (f₂ := f) (g₂ := g) (p₁ := 𝟙 X) (p₂ := 𝟙 X) (q₁ := 𝟙 Y)
    (q₂ := 𝟙 Y) (r₁ := 𝟙 Z) (r₂ := 𝟙 Z) (by simp) (by simp) (by simp) (by simp) hf hg hf hg
    hα.isWeakEquivalence_lift hβ.isWeakEquivalence_lift hγ.isWeakEquivalence_lift rfl
  rw [hoPullback.lift_congr _ (hoPullback.map_id f g) (hoPullback.map_id f g)] at h
  exact h

/-- Two points of a homotopy fibre of a homotopy monomorphism are joined by an edge. -/
theorem nonempty_edge_hoPullback_of_diag {f : A ⟶ B} (hf : IsHomotopyPullback (𝟙 A) (𝟙 A) f f)
    (g : Δ[0] ⟶ B) (p p' : (hoPullback f g) _⦋0⦌) : Nonempty (SSet.Edge p p') := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback (𝟙 B) g
  let Φ : hoPullback f g ⟶ hoPullback (𝟙 B) g :=
    hoPullback.map f (𝟙 _) (𝟙 B) (by simp) (by simp)
  have hΦ : IsHomotopyPullback (𝟙 (hoPullback f g)) (𝟙 (hoPullback f g)) Φ Φ :=
    isHomotopyPullback_diag_hoPullback_map _ _ hf
      (isHomotopyPullback_diag_of_isWeakEquivalence (isWeakEquivalence_id _))
      (isHomotopyPullback_diag_of_isWeakEquivalence (isWeakEquivalence_id _))
  have := kanComplex_hoPullback Φ Φ
  obtain ⟨e⟩ : Nonempty (SSet.Edge (Φ.app _ p) (Φ.app _ p')) :=
    nonempty_edge_of_π₀_mk_eq _ ((isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 B) g).bijective_mapπ₀.1
      (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        exact congrArg SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))))
  obtain ⟨q, hq₀, hq₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  let P : Δ[0] ⟶ hoPullback f g := SSet.yonedaEquiv.symm p
  let P' : Δ[0] ⟶ hoPullback f g := SSet.yonedaEquiv.symm p'
  have hP : ∀ v : (hoPullback f g) _⦋0⦌,
      SSet.yonedaEquiv.symm v ≫ Φ = SSet.const (Φ.app _ v) := fun v => by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  let w : (hoPullback Φ Φ) _⦋0⦌ := SSet.yonedaEquiv
    (hoPullback.mk (f := Φ) (g := Φ) P P' q (by rw [hq₀, hP]) (by rw [hq₁, hP]))
  obtain ⟨c, hc⟩ := hΦ.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk w)
  induction c using SSet.π₀.rec with | _ s =>
  refine nonempty_edge_of_π₀_mk_eq _ (Eq.trans (b := SSet.π₀.mk s) ?_ (Eq.symm ?_))
  · have h := congrArg (SSet.mapπ₀ (hoPullback.fst Φ Φ)) hc
    rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_fst, SSet.mapπ₀_id_apply, SSet.mapπ₀_mk,
      ← SSet.yonedaEquiv_comp, hoPullback.mk_fst, Equiv.apply_symm_apply] at h
    exact h.symm
  · have h := congrArg (SSet.mapπ₀ (hoPullback.snd Φ Φ)) hc
    rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_snd, SSet.mapπ₀_id_apply, SSet.mapπ₀_mk,
      ← SSet.yonedaEquiv_comp, hoPullback.mk_snd, Equiv.apply_symm_apply] at h
    exact h.symm

omit [SSet.KanComplex A] in
/-- Paths lift along compatible Kan fibrations with a prescribed start over a homotopy
monomorphism: a path `k` from the image of `z`, and a path `h` downstairs from the image of `x`
with the image of the end of `k` as its end, give a path over `h` with that end from the image of
a point over `x`. -/
theorem exists_lift_path {E E' : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex E']
    {p : E ⟶ E'} [Fibration p] {r : A ⟶ B} [Fibration r] {Φ : E ⟶ A} {Φ' : E' ⟶ B}
    (w : p ≫ Φ' = Φ ≫ r) (hΦ' : IsHomotopyPullback (𝟙 E') (𝟙 E') Φ' Φ') (z : Δ[0] ⟶ E)
    (x : Δ[0] ⟶ E') (k : Δ[1] ⟶ A) (hk : intervalVertex 0 ≫ k = z ≫ Φ) (h : Δ[1] ⟶ B)
    (h₀ : intervalVertex 0 ≫ h = x ≫ Φ')
    (h₁ : intervalVertex 1 ≫ h = intervalVertex 1 ≫ k ≫ r) :
    ∃ (z' : Δ[0] ⟶ E) (k' : Δ[1] ⟶ A), z' ≫ p = x ∧ intervalVertex 0 ≫ k' = z' ≫ Φ ∧
      intervalVertex 1 ≫ k' = intervalVertex 1 ≫ k ∧ k' ≫ r = h := by
  classical
  let g : Δ[0] ⟶ B := intervalVertex 1 ≫ k ≫ r
  let t : Δ[1] ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  let P : Δ[0] ⟶ hoPullback Φ' g := hoPullback.mk (z ≫ p) (𝟙 _) (pathSpace.ofHom (k ≫ r))
    (by rw [pathSpace.ofHom_ev, Category.assoc, w, ← Category.assoc z, ← hk, Category.assoc])
    (by rw [pathSpace.ofHom_ev, Category.id_comp])
  let P' : Δ[0] ⟶ hoPullback Φ' g := hoPullback.mk x (𝟙 _) (pathSpace.ofHom h)
    (by rw [pathSpace.ofHom_ev]; exact h₀.symm)
    (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact h₁.symm)
  obtain ⟨e⟩ := nonempty_edge_hoPullback_of_diag hΦ' g (SSet.yonedaEquiv P) (SSet.yonedaEquiv P')
  let ε : Δ[1] ⟶ hoPullback Φ' g := SSet.yonedaEquiv.symm e.edge
  have hε₀ : intervalVertex 0 ≫ ε = P := SSet.yonedaEquiv.injective
    ((congrArg SSet.yonedaEquiv (intervalVertex_zero_comp_edge e)).trans
      (SSet.yonedaEquiv_const _))
  have hε₁ : intervalVertex 1 ≫ ε = P' := SSet.yonedaEquiv.injective
    ((congrArg SSet.yonedaEquiv (intervalVertex_one_comp_edge e)).trans
      (SSet.yonedaEquiv_const _))
  let M : Δ[1] ⟶ E' := ε ≫ hoPullback.fst Φ' g
  -- the square of the path components
  let sq : Δ[1] ⊗ Δ[1] ⟶ B := MonoidalClosed.uncurry (ε ≫ hoPullback.path Φ' g)
  have sqL : pathSpace.incl Δ[1] 0 ≫ sq = M ≫ Φ' := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
  have sqR : pathSpace.incl Δ[1] 1 ≫ sq = t ≫ g := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (ε ≫ hoPullback.snd Φ' g) t]
  have sqEnd : ∀ (i : Fin 2) (γ : Δ[1] ⟶ B),
      intervalVertex i ≫ ε ≫ hoPullback.path Φ' g = pathSpace.ofHom γ →
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ sq = γ := fun i γ hγ => by
    have h' := congrArg MonoidalClosed.uncurry hγ
    rw [MonoidalClosed.uncurry_natural_left, pathSpace.ofHom, MonoidalClosed.uncurry_curry] at h'
    have e₁ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 Δ[1]) t ≫ Δ[1] ◁ intervalVertex i := by
      ext : 1 <;> simp [intervalVertex, SSet.comp_const]
    rw [e₁, Category.assoc, h', lift_fst_assoc, Category.id_comp]
  obtain ⟨G, hG, -, hG₀⟩ := exists_lift_cylinder_of_mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (snd _ _ ≫ M) (fst _ _ ≫ SSet.Subcomplex.isInitialBot.to E) 0 z
    (by ext n ⟨⟨_, hx⟩, _⟩; simp at hx) (by
      rw [lift_snd_assoc]
      show z ≫ p = intervalVertex 0 ≫ ε ≫ hoPullback.fst Φ' g
      rw [reassoc_of% hε₀, hoPullback.mk_fst])
    (by ext n ⟨_, hx⟩; simp at hx)
  let N : Δ[1] ⟶ E := lift t (𝟙 _) ≫ G
  have hN : N ≫ p = M := by rw [Category.assoc, hG, lift_snd_assoc, Category.id_comp]
  have hN₀ : intervalVertex 0 ≫ N = z := by
    refine Eq.trans ?_ hG₀
    rw [← Category.assoc]
    refine congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp; rfl))
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  -- the two ends of the interval
  let S : (Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun m => {y | y = SSet.stdSimplex.const 1 0 m ∨ y = SSet.stdSimplex.const 1 1 m}
      map := fun {m m'} a y hy => by
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl }
  let hS : (S : SSet.{u}) ⊗ Δ[1] ⟶ A :=
    { app := fun m => ↾fun y => if y.1.1 = SSet.stdSimplex.const 1 0 m then (N ≫ Φ).app m y.2
        else (t ≫ intervalVertex 1 ≫ k).app m y.2
      naturality := fun m m' a => by
        refine ConcreteCategory.hom_ext _ _ fun y => ?_
        rcases y.1.2 with hy | hy
        · refine (if_pos ?_).trans (Eq.trans ?_ (congrArg (A.map a) (if_pos hy).symm))
          · exact congrArg ((Δ[1] : SSet.{u}).map a) hy
          · exact NatTrans.naturality_apply (N ≫ Φ) a y.2
        · have hne : ∀ n : SimplexCategoryᵒᵖ, SSet.stdSimplex.const.{u} 1 1 n ≠
              SSet.stdSimplex.const 1 0 n := fun n h' =>
            absurd (congrArg (fun v => SSet.stdSimplex.asOrderHom v 0) h')
              (show (1 : Fin 2) ≠ 0 by decide)
          refine (if_neg ?_).trans (Eq.trans ?_ (congrArg (A.map a)
            (if_neg (hy ▸ hne m)).symm))
          · intro h'
            exact hne m' ((congrArg ((Δ[1] : SSet.{u}).map a) hy).symm.trans h')
          · exact NatTrans.naturality_apply (t ≫ intervalVertex 1 ≫ k) a y.2 }
  have hS₀ : ∀ {m} (y : ((S : SSet.{u}) ⊗ Δ[1]).obj m),
      y.1.1 = SSet.stdSimplex.const 1 0 m → hS.app m y = (N ≫ Φ).app m y.2 :=
    fun y hy => if_pos hy
  have hS₁ : ∀ {m} (y : ((S : SSet.{u}) ⊗ Δ[1]).obj m),
      y.1.1 = SSet.stdSimplex.const 1 1 m →
        hS.app m y = (t ≫ intervalVertex 1 ≫ k).app m y.2 :=
    fun {m} y hy => if_neg (hy ▸ fun h' => absurd
      (congrArg (fun v => SSet.stdSimplex.asOrderHom v 0) h') (show (1 : Fin 2) ≠ 0 by decide))
  obtain ⟨G₂, hG₂, hG₂S, -⟩ := exists_lift_cylinder_of_mono S.ι sq hS 0 k
    (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_
      rcases y.1.2 with hy | hy
      · refine (congrArg (r.app m) (hS₀ y hy)).trans ?_
        refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((congrArg (N ≫ ·) w.symm).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Φ') hN).trans sqL.symm))) m) y.2) ?_
        exact congrArg (fun v => sq.app m (v, y.2)) hy.symm
      · refine (congrArg (r.app m) (hS₁ y hy)).trans ?_
        refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app sqR m) y.2).symm ?_
        exact congrArg (fun v => sq.app m (v, y.2)) hy.symm)
    (sqEnd 0 (k ≫ r) (by rw [reassoc_of% hε₀, hoPullback.mk_path])).symm
    (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_
      rcases y.2 with hy | hy
      · refine Eq.trans ?_ (hS₀ (y, SSet.stdSimplex.const 1 0 m) hy).symm
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
            (hk.trans (congrArg (· ≫ Φ) hN₀.symm))) m) y)
        exact congrArg (k.app m) hy
      · refine Eq.trans ?_ (hS₁ (y, SSet.stdSimplex.const 1 0 m) hy).symm
        exact congrArg (k.app m) hy)
  have hend : ∀ i : Fin 2, intervalVertex i ≫ lift (𝟙 Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G₂ =
        intervalVertex 1 ≫ if i = 0 then N ≫ Φ else t ≫ intervalVertex 1 ≫ k := fun i => by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_
    let v : (S : SSet.{u}).obj m := ⟨SSet.stdSimplex.const 1 i m, by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
    refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hG₂S m)
      ((v, SSet.stdSimplex.const 1 1 m) : ((S : SSet.{u}) ⊗ Δ[1]).obj m)) ?_
    fin_cases i
    · exact hS₀ _ rfl
    · exact hS₁ _ rfl
  refine ⟨intervalVertex 1 ≫ N, lift (𝟙 Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G₂, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hN]
    show intervalVertex 1 ≫ ε ≫ hoPullback.fst Φ' g = x
    rw [reassoc_of% hε₁, hoPullback.mk_fst]
  · exact (hend 0).trans ((Category.assoc _ _ _).symm)
  · exact (hend 1).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ intervalVertex 1 ≫ k)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)))
  · rw [Category.assoc, hG₂]
    exact sqEnd 1 h (by rw [reassoc_of% hε₁, hoPullback.mk_path])

end HigherCat.Bridge
