import Canon.AlgebraicTopology.Spectrum.HomotopySpectralObject.Fibre
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.HomotopyGroup.MappingFiber

/-!
# The exact sequence of the homotopy fibre of a based map

For a based map `f : X ⟶ Y` with homotopy fibre `F(f)` the sequence
`π_{d+3} X → π_{d+3} Y → π_{d+2} F(f) → π_{d+2} X → π_{d+2} Y` is exact. Its connecting homomorphism
sends the class of a cube `y` of `Y` to the class of the cube `t ↦ (∗, s ↦ y(s, t))` of `F(f)`.
-/

universe v

open CategoryTheory Topology.Homotopy unitInterval

noncomputable section

namespace ComplementaryLemmas

section CubeClass

variable {X : PointedTopCat.{v}} {d : ℕ}

/-- The class in `π_{d+2} X` of a cube. -/
def cubeClass (γ : Ω^ (Fin (d + 2)) X.right X.pt) : (homotopyModule d).obj X :=
  Additive.ofMul (Quotient.mk _ γ : HomotopyGroup.Pi (d + 2) _ _)

/-- Every element of `π_{d+2} X` is the class of a cube. -/
theorem exists_cubeClass_eq (x : (homotopyModule d).obj X) : ∃ γ, cubeClass γ = x :=
  Quotient.exists_rep (α := Ω^ (Fin (d + 2)) X.right X.pt) x

/-- Two cubes have the same class if and only if they are homotopic. -/
theorem cubeClass_eq_iff {γ γ' : Ω^ (Fin (d + 2)) X.right X.pt} :
    cubeClass γ = cubeClass γ' ↔ GenLoop.Homotopic γ γ' :=
  Quotient.eq

/-- The class of a cube is zero if and only if the cube is null-homotopic. -/
theorem cubeClass_eq_zero_iff {γ : Ω^ (Fin (d + 2)) X.right X.pt} :
    cubeClass γ = 0 ↔ GenLoop.Homotopic γ GenLoop.const :=
  cubeClass_eq_iff

end CubeClass

section CubeOfLoops

variable {W : Type*} [TopologicalSpace W] {w : W} {n : ℕ}

/-- A cube of loops as a cube of one more dimension: the first coordinate is the time of the loops,
which run backwards. -/
def cubeOfLoops (ω : Ω^ (Fin n) (Path w w) (Path.refl w)) : Ω^ (Fin (n + 1)) W w :=
  ⟨⟨fun c => ω (Fin.tail c) (σ (c 0)), continuous_eval.comp ((ω.1.continuous.comp
      (continuous_pi fun i => continuous_apply i.succ)).prodMk
        (continuous_symm.comp (continuous_apply 0)))⟩, fun c ⟨i, hi⟩ => by
    change ω (Fin.tail c) (σ (c 0)) = w
    induction i using Fin.cases with
    | zero => rcases hi with h | h <;> rw [h] <;> simp
    | succ j => exact congrArg (fun p : Path w w => p _) (ω.2 (Fin.tail c) ⟨j, hi⟩)⟩

/-- Homotopic cubes of loops give homotopic cubes. -/
theorem cubeOfLoops_homotopic {ω ω' : Ω^ (Fin n) (Path w w) (Path.refl w)}
    (h : GenLoop.Homotopic ω ω') : GenLoop.Homotopic (cubeOfLoops ω) (cubeOfLoops ω') := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun p => H (p.1, Fin.tail p.2) (σ (p.2 0))
    continuous_toFun := continuous_eval.comp ((H.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))).prodMk
        (continuous_symm.comp ((continuous_apply 0).comp continuous_snd)))
    map_zero_left := fun c => congrArg (fun p : Path w w => p (σ (c 0))) (H.apply_zero _)
    map_one_left := fun c => congrArg (fun p : Path w w => p (σ (c 0))) (H.apply_one _)
    prop' := fun r c ⟨i, hi⟩ => by
      change H (r, Fin.tail c) (σ (c 0)) = ω (Fin.tail c) (σ (c 0))
      induction i using Fin.cases with
      | zero => rcases hi with h | h <;> rw [h] <;> simp
      | succ j => exact congrArg (fun p : Path w w => p _) (H.eq_fst r ⟨j, hi⟩) }⟩

/-- A cube as a cube of loops of one dimension less. -/
def loopsOfCube (γ : Ω^ (Fin (n + 1)) W w) : Ω^ (Fin n) (Path w w) (Path.refl w) :=
  have h : Continuous fun p : (Fin n → I) × I => γ (Fin.cons (σ p.2) p.1) := γ.1.continuous.comp
    (Continuous.finCons (A := fun _ => I) (continuous_symm.comp continuous_snd) continuous_fst)
  ⟨⟨fun t => ⟨⟨fun s => γ (Fin.cons (σ s) t), h.comp (Continuous.prodMk_right t)⟩,
      γ.2 _ ⟨0, .inr symm_zero⟩, γ.2 _ ⟨0, .inl symm_one⟩⟩, Path.continuous_uncurry_iff.1 h⟩,
    fun _ ⟨i, hi⟩ => Path.ext (funext fun _ => γ.2 _ ⟨i.succ, hi⟩)⟩

/-- A cube is the cube made from its cube of loops. -/
theorem cubeOfLoops_loopsOfCube (γ : Ω^ (Fin (n + 1)) W w) : cubeOfLoops (loopsOfCube γ) = γ :=
  GenLoop.ext _ _ fun c => congrArg γ (by rw [symm_symm]; exact Fin.cons_self_tail c)

end CubeOfLoops

variable {X Y : PointedTopCat.{v}} (f : X ⟶ Y)

/-- The image of a cube under a based map. -/
def mapCube {n : ℕ} (γ : Ω^ (Fin n) X.right X.pt) : Ω^ (Fin n) Y.right Y.pt :=
  ⟨f.right.hom.comp γ.1, fun y hy => (congrArg f.right.hom (γ.2 y hy)).trans (basedMap_pt f)⟩

/-- The paths of the homotopy fibre `F(f)` start at the base point. This map turns them round. -/
def turnFibre : C((PointedTopCat.homotopyFiber f).right, f.right.hom.MappingFiber Y.pt) :=
  ⟨fun q => ⟨(q.1.1, q.1.2.comp ⟨σ, continuous_symm⟩),
      (congrArg q.1.2 symm_zero).trans q.2.2, (congrArg q.1.2 symm_one).trans q.2.1⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((ContinuousMap.continuous_precomp _).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- The inverse of `turnFibre`. -/
def turnFibreBack : C(f.right.hom.MappingFiber Y.pt, (PointedTopCat.homotopyFiber f).right) :=
  ⟨fun q => ⟨(q.1.1, q.1.2.comp ⟨σ, continuous_symm⟩),
      (congrArg q.1.2 symm_zero).trans q.2.2, (congrArg q.1.2 symm_one).trans q.2.1⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((ContinuousMap.continuous_precomp _).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- Turning the paths round twice does nothing. -/
theorem turnFibreBack_turnFibre (q : (PointedTopCat.homotopyFiber f).right) :
    turnFibreBack f (turnFibre f q) = q :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => congrArg q.1.2 (symm_symm s)))

/-- A family of loops of `Y` as a family of points of the homotopy fibre of `f : X ⟶ Y`. -/
def loopsInFibre {P : Type*} [TopologicalSpace P] (y : C(P × I, Y.right))
    (h₀ : ∀ p, y (p, 0) = Y.pt) (h₁ : ∀ p, y (p, 1) = Y.pt) :
    C(P, (PointedTopCat.homotopyFiber f).right) :=
  ⟨fun p => ⟨(X.pt, y.curry p), h₀ p, (h₁ p).trans (basedMap_pt f).symm⟩,
    (continuous_const.prodMk y.curry.continuous).subtype_mk _⟩

/-- A cube `y` of `Y` as the cube `t ↦ (∗, s ↦ y(s, t))` of the homotopy fibre of `f : X ⟶ Y`. -/
def cubeInFibre {n : ℕ} (y : Ω^ (Fin (n + 1)) Y.right Y.pt) :
    Ω^ (Fin n) (PointedTopCat.homotopyFiber f).right (PointedTopCat.homotopyFiber f).pt :=
  ⟨loopsInFibre f ⟨fun p => y (Fin.cons p.2 p.1),
      y.1.continuous.comp (Continuous.finCons (A := fun _ => I) continuous_snd continuous_fst)⟩
      (fun _ => y.2 _ ⟨0, .inl rfl⟩) fun _ => y.2 _ ⟨0, .inr rfl⟩,
    fun _ ⟨i, hi⟩ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => y.2 _ ⟨i.succ, hi⟩))⟩

/-- Homotopic cubes of `Y` give homotopic cubes of the homotopy fibre. -/
theorem cubeInFibre_homotopic {n : ℕ} {y y' : Ω^ (Fin (n + 1)) Y.right Y.pt}
    (h : GenLoop.Homotopic y y') : GenLoop.Homotopic (cubeInFibre f y) (cubeInFibre f y') := by
  obtain ⟨H⟩ := h
  have hH (r : I) {c : Fin (n + 1) → I} (hc : c ∈ Cube.boundary (Fin (n + 1))) :
      H (r, c) = Y.pt := (H.eq_fst r hc).trans (y.2 c hc)
  exact ⟨{
    toContinuousMap := loopsInFibre f
      ⟨fun p : (I × (Fin n → I)) × I => H (p.1.1, Fin.cons p.2 p.1.2),
        H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (Continuous.finCons
          (A := fun _ => I) continuous_snd (continuous_snd.comp continuous_fst)))⟩
      (fun p => hH p.1 ⟨0, .inl rfl⟩) fun p => hH p.1 ⟨0, .inr rfl⟩
    map_zero_left := fun _ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => H.apply_zero _))
    map_one_left := fun _ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => H.apply_one _))
    prop' := fun r _ ⟨i, hi⟩ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
      H.eq_fst r ⟨i.succ, hi⟩)) }⟩

/-- Cubes of `Y` that are joined along a coordinate after the first are joined in the homotopy
fibre. -/
theorem cubeInFibre_transAt {n : ℕ} (i : Fin n) (p q : Ω^ (Fin (n + 1)) Y.right Y.pt) :
    cubeInFibre f (GenLoop.transAt i.succ p q) =
      GenLoop.transAt i (cubeInFibre f p) (cubeInFibre f q) := by
  refine GenLoop.ext _ _ fun t => ?_
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    exact (if_pos h).trans (congrArg p (Fin.cons_update (α := fun _ => I) s t i _).symm)
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => ?_))
    exact (if_neg h).trans (congrArg q (Fin.cons_update (α := fun _ => I) s t i _).symm)

/-- The connecting homomorphism `π_{d+3} Y → π_{d+2} F(f)` of a based map `f : X ⟶ Y`. -/
def fibreConnecting (d : ℕ) :
    (homotopyModule (d + 1)).obj Y ⟶ (homotopyModule d).obj (PointedTopCat.homotopyFiber f) :=
  let φ : HomotopyGroup.Pi (d + 3) Y.right Y.pt →*
      HomotopyGroup.Pi (d + 2) (PointedTopCat.homotopyFiber f).right
        (PointedTopCat.homotopyFiber f).pt :=
    { toFun := Quotient.map (cubeInFibre f) fun _ _ => cubeInFibre_homotopic f
      map_one' := congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun p q =>
        (congrArg (Quotient.map (cubeInFibre f) fun _ _ => cubeInFibre_homotopic f)
          (HomotopyGroup.mul_spec (i := Fin.succ 0))).trans <|
            (congrArg (Quotient.mk _) (cubeInFibre_transAt f 0 q p)).trans
              (HomotopyGroup.mul_spec (i := 0)).symm }
  ModuleCat.ofHom (MonoidHom.toAdditive φ).toIntLinearMap

open ContinuousMap MappingFiber

/-- Exactness of `π_{d+2} F(f) → π_{d+2} X → π_{d+2} Y`. -/
theorem exact_fibreProj (d : ℕ) : Function.Exact
    ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj f)) ((homotopyModule d).map f) := by
  intro x
  obtain ⟨γ, rfl⟩ := exists_cubeClass_eq x
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨H⟩ := cubeClass_eq_zero_iff.1 h
    exact ⟨cubeClass (GenLoop.map (turnFibreBack f)
      (liftGenLoop f.right.hom (basedMap_pt f) γ H)), rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨δ, rfl⟩ := exists_cubeClass_eq z
    rw [← hz]
    exact cubeClass_eq_zero_iff.2 ⟨projHomotopy f.right.hom (basedMap_pt f)
      (GenLoop.map (turnFibre f) δ)⟩

/-- Exactness of `π_{d+3} Y → π_{d+2} F(f) → π_{d+2} X`. -/
theorem exact_fibreConnecting_proj (d : ℕ) : Function.Exact (fibreConnecting f d)
    ((homotopyModule d).map (PointedTopCat.homotopyFiber.proj f)) := by
  intro z
  obtain ⟨δ, rfl⟩ := exists_cubeClass_eq z
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨K⟩ := cubeClass_eq_zero_iff.1 h
    have e : (turnFibreBack f).comp (GenLoop.map (turnFibre f) δ).1 = δ.1 :=
      ContinuousMap.ext fun t => turnFibreBack_turnFibre f (δ t)
    have h' := HomotopicRel.comp_continuousMap ⟨homotopyToLoop f.right.hom (basedMap_pt f)
      (GenLoop.map (turnFibre f) δ) K⟩ (turnFibreBack f)
    rw [e] at h'
    exact ⟨cubeClass (cubeOfLoops (loopOfNullHomotopy f.right.hom (basedMap_pt f)
      (GenLoop.map (turnFibre f) δ) K)), cubeClass_eq_iff.2 h'.symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨γ, rfl⟩ := exists_cubeClass_eq y
    rw [← hy]
    exact cubeClass_eq_zero_iff.2 (GenLoop.Homotopic.refl _)

/-- Exactness of `π_{d+3} X → π_{d+3} Y → π_{d+2} F(f)`. -/
theorem exact_map_fibreConnecting (d : ℕ) :
    Function.Exact ((homotopyModule (d + 1)).map f) (fibreConnecting f d) := by
  let Φ := (PointedTopCat.loop.map f).right.hom
  intro y
  obtain ⟨γ, rfl⟩ := exists_cubeClass_eq y
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨L⟩ := (cubeClass_eq_zero_iff.1 h).map (turnFibre f)
    have h' := cubeOfLoops_homotopic
      (ω := mapCube (PointedTopCat.loop.map f)
        (loopOfFiberNullHomotopy f.right.hom (basedMap_pt f) (loopsOfCube γ) L))
      ⟨loopMapHomotopy f.right.hom (basedMap_pt f) Φ (fun _ _ => rfl) (loopsOfCube γ) L⟩
    rw [cubeOfLoops_loopsOfCube] at h'
    exact ⟨cubeClass (cubeOfLoops (loopOfFiberNullHomotopy f.right.hom (basedMap_pt f)
      (loopsOfCube γ) L)), cubeClass_eq_iff.2 h'⟩
  · rintro ⟨x, hx⟩
    obtain ⟨ξ, rfl⟩ := exists_cubeClass_eq x
    have h' : GenLoop.Homotopic (cubeInFibre f (mapCube f (cubeOfLoops (loopsOfCube ξ))))
      GenLoop.const := HomotopicRel.comp_continuousMap ⟨ofLoopMapHomotopy f.right.hom
        (basedMap_pt f) Φ (fun _ _ => rfl) (loopsOfCube ξ)⟩ (turnFibreBack f)
    rw [cubeOfLoops_loopsOfCube] at h'
    rw [← hx]
    exact cubeClass_eq_zero_iff.2 h'

end ComplementaryLemmas
