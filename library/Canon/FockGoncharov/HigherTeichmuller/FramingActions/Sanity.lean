/-
Tests for duals, Weyl images and rotations of framed local systems.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.FockGoncharov.HigherTeichmuller.Chart.Sanity
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality.Sanity
import Canon.FockGoncharov.HigherTeichmuller.FramingActions.Witnesses.Annulus
import Canon.Lemmas.FurtherTheory.DualSystem.Puncture
import Canon.Lemmas.FurtherTheory.RotationImage.Components
import Canon.Lemmas.FurtherTheory.RotationImage.Independence
import Canon.Lemmas.FurtherTheory.RotationImage.SquareRotation
import Canon.Lemmas.FockGoncharov.GaugeSystem
import Canon.Lemmas.FockGoncharov.TetrahedralCorner
import Canon.Lemmas.FockGoncharov.ConstantCorners
import Canon.Lemmas.FockGoncharov.TriangleDiscSystem
import Canon.Lemmas.FockGoncharov.TriangleDiscRotation
import Canon.Lemmas.FockGoncharov.SemisimplePuncture
import Mathlib.Tactic

/-!
# Tests for the symmetries of framed local systems

The examples with special points live on the disc with three of them, on the square with its
four corners and, with monodromy, on the annulus with one on each circle; those with punctures on
the surface of a tetrahedron less its corners, of which `corner 0` is shown to be interior, and,
with monodromy, on the punctured plane.
-/

namespace FockGoncharov.FramingActionsSanity

open Filter Topology Matrix Surface ChartSanity TriangleDisc
open scoped MatrixGroups

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-! ### Duals -/

/-- Every framed local system has a dual. -/
theorem exists_dual (L : FramedLocalSystem K m P) : ∃ L', IsDualSystem L L' :=
  ⟨_, isDualSystem_dualSystem L⟩

/-- Two duals agree: the same transport, and the same flags near every marked point. -/
theorem dual_unique {L L' L'' : FramedLocalSystem K m P} (h : IsDualSystem L L')
    (h' : IsDualSystem L L'') : L'.IsIsomorphic L'' :=
  ⟨fun _ => 1, fun x y γ => by rw [h.1, h'.1]; simp, fun p =>
    ((h.2 p).and (h'.2 p)).mono fun z hz => by rw [hz.1.unique hz.2, one_smul]⟩

/-- The dual of the dual is the first system. -/
theorem dual_dual {L L' : FramedLocalSystem K m P} (h : IsDualSystem L L') : IsDualSystem L' L :=
  ⟨fun x y γ => by rw [h.1, contragredient_contragredient],
    fun p => (h.2 p).mono fun _ hz => hz.symm⟩

/-- A flag near a marked point is moved to its dual: trivial transport, dual constant flags. -/
theorem dual_constant {Φ Ψ : P → Flag K m} (h : ∀ p, IsDualFlag (Φ p) (Ψ p)) :
    IsDualSystem (constantSystem Φ) (constantSystem Ψ) :=
  ⟨fun _ _ _ => (map_one _).symm, fun p => Eventually.of_forall fun _ => h p⟩

/-- Transport `A` becomes `(Aᵀ)⁻¹`: the system of a gauge goes to that of the contragredient
gauge, and to no other with a different transport. -/
theorem dual_gauge {η η' : ↥((P : Set M)ᶜ) → PGL(m, K)} {Φ Ψ : P → Flag K m}
    (h : ∀ p, IsDualFlag (Φ p) (Ψ p)) :
    IsDualSystem (gaugeSystem η Φ) (gaugeSystem (fun z => contragredient (η z)) Ψ) ∧
    (IsDualSystem (gaugeSystem η Φ) (gaugeSystem η' Ψ) → ∀ x y, Joined x y →
      η' y * (η' x)⁻¹ = contragredient (η y) * (contragredient (η x))⁻¹) :=
  ⟨⟨fun x y γ => by simp [transport_gaugeSystem],
    fun p => Eventually.of_forall fun z => (h p).smul _⟩,
    fun h' x y ⟨γ⟩ => by simpa [transport_gaugeSystem] using h'.1 x y γ⟩

/-- The dual of a point of the moduli space: systems are isomorphic exactly when their duals
are, by the contragredient of the change of trivialisation. -/
theorem dual_classes {L L' N N' : FramedLocalSystem K m P} (h : IsDualSystem L L')
    (k : IsDualSystem N N') : L'.IsIsomorphic N' ↔ L.IsIsomorphic N := by
  suffices key : ∀ {A A' B B' : FramedLocalSystem K m P}, IsDualSystem A A' → IsDualSystem B B' →
      A.IsIsomorphic B → A'.IsIsomorphic B' from ⟨key (dual_dual h) (dual_dual k), key h k⟩
  rintro A A' B B' ha hb ⟨η, ht, hf⟩
  refine ⟨fun z => contragredient (η z), fun x y γ => by
    rw [hb.1, ha.1, ht]; simp only [map_mul, map_inv], fun p => ?_⟩
  filter_upwards [ha.2 p, hb.2 p, hf p] with z hz hz' hzf
  rw [hzf] at hz'
  exact hz'.unique (hz.smul _)

/-- Dualising commutes with the homeomorphisms of the surface. -/
theorem dual_pushforward {L L' : FramedLocalSystem K m P} (h : IsDualSystem L L') (f : M ≃ₜ M)
    (hf : ∀ x, f x ∈ P ↔ x ∈ P) : IsDualSystem (L.pushforward f hf) (L'.pushforward f hf) := by
  refine ⟨fun x y γ => h.1 _ _ (γ.map (FramedLocalSystem.restrictHomeomorph f hf).symm.continuous),
    fun p => ?_⟩
  have ht : Tendsto (FramedLocalSystem.restrictHomeomorph f hf).symm
      (comap Subtype.val (𝓝 (p : M))) (comap Subtype.val (𝓝 (f.symm p))) :=
    tendsto_comap_iff.2 ((f.symm.continuous.tendsto _).comp tendsto_comap)
  exact ht.eventually (h.2 ⟨f.symm p, (hf _).1 (by simp)⟩)

/-- The involution of the source, `g ↦ w (gᵀ)⁻¹ w⁻¹` for a signed matrix `w` of the longest
element, on transports and by the induced map `g B ↦ w (gᵀ)⁻¹ w⁻¹ B` on flags, gives a system
isomorphic to the dual. -/
theorem dual_star {L L' L'' : FramedLocalSystem K m P} (h : IsDualSystem L L')
    {w : GL (Fin m) K} (hw : (permGL Fin.revPerm)⁻¹ * w⁻¹ ∈ HigherTeichmuller.borelUpper m K)
    (ht : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), transport L''.localSystem γ =
      ProjGenLinGroup.mk w * contragredient (transport L.localSystem γ) *
        (ProjGenLinGroup.mk w)⁻¹)
    (hf : ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ g : GL (Fin m) K,
      L.flag p z = g → L''.flag p z = (w * contragredientGL g * w⁻¹ : GL (Fin m) K)) :
    L'.IsIsomorphic L'' := by
  refine ⟨fun _ => ProjGenLinGroup.mk w, fun x y γ => by rw [ht, h.1], fun p => ?_⟩
  filter_upwards [h.2 p, hf p] with z hz hzf
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (L.flag p z)
  rw [← hg] at hz
  rw [hzf g hg.symm, hz.unique (isDualFlag_contragredientGL g)]
  refine QuotientGroup.eq.2 ?_
  have e : (w * contragredientGL g * w⁻¹)⁻¹ * (w * (contragredientGL g * permGL Fin.revPerm)) =
      ((permGL Fin.revPerm)⁻¹ * w⁻¹)⁻¹ := by group
  exact e ▸ (HigherTeichmuller.borelUpper m K).inv_mem hw

/-- For `m = 2` the involution is inner, so every system is isomorphic to its dual. -/
theorem dual_rank_two {L L' : FramedLocalSystem K 2 P} (h : IsDualSystem L L') :
    L.IsIsomorphic L' := by
  set J : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) (by simp [det_fin_two_of]) with hJ
  refine ⟨fun _ => ProjGenLinGroup.mk J, fun x y γ => by
    rw [h.1, FlagDualitySanity.contragredient_two], fun p => (h.2 p).mono fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (L.flag p z)
  rw [← hg] at hz ⊢
  refine hz.unique ((isDualFlag_mk_iff g (J * g)).2 fun i j hij => ?_)
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  simp [hJ, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  ring

/-! ### Duals of systems with monodromy -/

section DualPuncture

open FurtherTheory.DualPuncture UnipotentPuncture

/-- Upper unipotent monodromy `(1 c; 0 1)` with its fixed line goes to lower unipotent monodromy
`(1 0; -c 1)` with the line orthogonal to the first. -/
theorem dual_puncture_unipotent :
    IsDualSystem UnipotentPuncture.system (lowerSystem (-1)) := by
  refine ⟨fun x y γ => ?_, fun _ => Eventually.of_forall fun _ => ?_⟩
  · show lowerShift (-1) (.ofAdd (Complex.pathLogChange Subtype.val γ)) =
      contragredient (shift (.ofAdd (Complex.pathLogChange Subtype.val γ)))
    generalize Complex.pathLogChange Subtype.val γ = c
    simp only [shift, lowerShift, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      contragredient_mk]
    refine congrArg _ (Units.ext ?_)
    show (GeneralLinearGroup.mkOfDetNeZero _ _ : GL (Fin 2) ℂ).1 =
      (((GeneralLinearGroup.mkOfDetNeZero _ _ : GL (Fin 2) ℂ)⁻¹).1)ᵀ
    rw [Matrix.coe_units_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.inv_def, Matrix.adjugate_fin_two, det_fin_two]
  · exact (FlagDualitySanity.dual_standard : IsDualFlag ((1 : GL (Fin 2) ℂ) : Flag ℂ 2) _)

/-- The transposed monodromy `(1 0; c 1)`, with the same dual line, is not the dual: the
transpose needs its inverse. -/
theorem not_dual_puncture_transpose :
    ¬ IsDualSystem UnipotentPuncture.system (lowerSystem 1) := by
  intro h
  set z : ↥((origin : Set ℂ)ᶜ) := ⟨1, by simp⟩
  have e := (h.1 z z (circle z)).trans (dual_puncture_unipotent.1 z z (circle z)).symm
  change lowerShift 1 (.ofAdd (Complex.pathLogChange Subtype.val (circle z))) =
    lowerShift (-1) (.ofAdd (Complex.pathLogChange Subtype.val (circle z))) at e
  rw [pathLogChange_circle] at e
  simp only [lowerShift, MonoidHom.comp_apply] at e
  have hc := QuotientGroup.eq.1 e
  rw [GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨u, hu⟩ := hc
  rw [eq_inv_mul_iff_mul_eq] at hu
  have em := congrArg (fun A : GL (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ)) hu
  have e0 := congrFun (congrFun em 0) 0
  have e1 := congrFun (congrFun em 1) 0
  simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
  rw [e0, Units.val_one, mul_one] at e1
  exact mul_ne_zero (two_ne_zero (α := ℂ)) (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by linear_combination e1)

/-- Monodromy `diag (1, 2, 3)` framed by the eigenlines in their order goes to monodromy
`diag (1, 1/2, 1/3)` framed by the eigenlines the last first. -/
theorem dual_puncture_diagonal :
    IsDualSystem (diagonalSystem 1 1) (diagonalSystem (-1) Fin.revPerm) := by
  refine ⟨fun x y γ => ?_, fun _ => Eventually.of_forall fun _ => ?_⟩
  · show diagonalShift (-1) (.ofAdd (Complex.pathLogChange Subtype.val γ)) =
      contragredient (diagonalShift 1 (.ofAdd (Complex.pathLogChange Subtype.val γ)))
    generalize Multiplicative.ofAdd (Complex.pathLogChange Subtype.val γ) = c
    simp only [diagonalShift, MonoidHom.comp_apply, contragredient_mk]
    refine congrArg _ ?_
    have he : exponentialGL (-1) c = (exponentialGL 1 c)⁻¹ := eq_inv_of_mul_eq_one_left <|
      Units.ext <| by
        simp [exponentialGL, GeneralLinearGroup.mkOfDetNeZero, exponential_neg]
    refine Units.ext ?_
    show _ = (((exponentialGL 1 c)⁻¹ : GL (Fin 3) ℂ).1)ᵀ
    rw [← he]
    simp [exponentialGL, GeneralLinearGroup.mkOfDetNeZero]
  · show IsDualFlag ((permGL 1 : GL (Fin 3) ℂ) : Flag ℂ 3) _
    rw [show (permGL 1 : GL (Fin 3) ℂ) = 1 from Units.ext (by simp [permGL])]
    exact FlagDualitySanity.dual_standard

/-- For `m = 3` the involution is no isomorphism: this system is not isomorphic to its dual. -/
theorem not_dual_rank_three {L' : FramedLocalSystem ℂ 3 origin}
    (h : IsDualSystem (diagonalSystem 1 1) L') : ¬ (diagonalSystem 1 1).IsIsomorphic L' := by
  rintro ⟨η, ht, -⟩
  set z : ↥((origin : Set ℂ)ᶜ) := ⟨1, by simp⟩
  refine diagonal_not_conj_inverse ⟨η z, ?_⟩
  rw [← pathLogChange_circle z]
  refine (ht z z (circle z)).symm.trans ((h.1 z z (circle z)).trans ?_)
  exact (dual_puncture_diagonal.1 z z (circle z)).symm

end DualPuncture

/-! ### The disc with three special points -/

section Disc

variable {Φ Ψ : Fin 3 → Flag K m}

/-- The flag at a corner of the face is the one prescribed at that special point. -/
theorem isCornerFlag_disc_iff (i : Fin 3) (y : idealTriangle) (G : Flag K m) :
    IsCornerFlag triangulation (discSystem Φ) () i y G ↔ G = Φ i := by
  rw [discSystem, isCornerFlag_constant_iff (p := ⟨mark i, mark_mem i⟩) (tendsto_corner i),
    markIndex_mark]

/-- All three sides of the face are boundary intervals. -/
theorem isBoundaryEdge_disc (k : Fin 3) :
    triangulation.IsBoundaryEdge (triangulation.side () k) :=
  ⟨((), k), rfl, fun _ hq => Prod.ext rfl hq⟩

/-- The rotation by one moves the flags clockwise: the new flag at the corner `k` is the old one
at the corner `k + 1`, which follows it counterclockwise. -/
theorem rotation_disc :
    IsRotationImage triangulation (discSystem Φ) (discSystem fun k => Φ (k + 1)) :=
  ⟨rfl, fun p hp => absurd (marks_subset_boundary p) hp,
    fun _ k _ => ⟨Φ (k + 1), (isCornerFlag_disc_iff _ _ _).2 rfl,
      (isCornerFlag_disc_iff _ _ _).2 rfl⟩⟩

/-- It is the pushforward by the homeomorphism that moves each special point to the next one
clockwise: the new system has the old flag of a point at the image of that point. -/
theorem rotation_disc_pushforward :
    IsRotationImage triangulation (discSystem Φ)
      ((discSystem Φ).pushforward rotate rotate_mem_marks) := by
  suffices h : (discSystem Φ).pushforward rotate rotate_mem_marks = discSystem fun k => Φ (k + 1) by
    rw [h]; exact rotation_disc
  have hflag : ((discSystem Φ).pushforward rotate rotate_mem_marks).flag =
      (discSystem fun k => Φ (k + 1)).flag := funext fun p => funext fun z => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 p.2
    obtain rfl : p = ⟨mark i, mark_mem i⟩ := Subtype.ext hi.symm
    simp only [FramedLocalSystem.pushforward, discSystem, constantSystem, rotate_symm_mark,
      markIndex_mark]
  have hsys : ((discSystem Φ).pushforward rotate rotate_mem_marks).localSystem =
      (discSystem fun k => Φ (k + 1)).localSystem := rfl
  revert hflag hsys
  generalize (discSystem Φ).pushforward rotate rotate_mem_marks = L
  generalize (discSystem fun k => Φ (k + 1)) = L'
  rintro hflag hsys
  cases L; cases L'; cases hflag; cases hsys; rfl

/-- For three lines of the plane the line of the corner `1` moves to the corner `0`. -/
theorem rotation_disc_lines :
    ∀ Φ : Fin 3 → Flag ℚ 2, IsRotationImage triangulation (discSystem Φ)
      (discSystem fun k => Φ (k + 1)) :=
  fun _ => rotation_disc

/-- So three flags are rotated to the shifted ones and to nothing else; with two different
flags neither the counterclockwise shift nor no shift is a rotation. -/
theorem rotation_disc_iff :
    IsRotationImage triangulation (discSystem Φ) (discSystem Ψ) ↔ ∀ k, Ψ k = Φ (k + 1) := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · obtain ⟨G, hG, hG'⟩ := h.2.2 () k (isBoundaryEdge_disc k)
    rw [← (isCornerFlag_disc_iff _ _ _).1 hG', (isCornerFlag_disc_iff _ _ _).1 hG]
  · rw [show Ψ = fun k => Φ (k + 1) from funext h]
    exact rotation_disc

/-- Three rotations of the disc with three special points bring every flag back. -/
theorem rotation_disc_cube {Φ₁ Φ₂ Φ₃ : Fin 3 → Flag K m}
    (h₁ : IsRotationImage triangulation (discSystem Φ) (discSystem Φ₁))
    (h₂ : IsRotationImage triangulation (discSystem Φ₁) (discSystem Φ₂))
    (h₃ : IsRotationImage triangulation (discSystem Φ₂) (discSystem Φ₃)) : Φ₃ = Φ :=
  funext fun k => by
    rw [rotation_disc_iff.1 h₃, rotation_disc_iff.1 h₂, rotation_disc_iff.1 h₁]
    congr 1
    revert k; decide

/-- At special points an element of the Weyl groups changes nothing. -/
theorem weyl_disc (w : marks → Equiv.Perm (Fin m)) :
    IsWeylImage w (discSystem Φ) (discSystem Φ) :=
  ⟨rfl, fun p => Eventually.of_forall fun _ =>
    ⟨fun _ => rfl, fun hp => absurd (marks_subset_boundary p) hp⟩⟩

/-- The special points are limits of points of the punctured disc. -/
theorem neBot_mark (i : Fin 3) :
    NeBot (comap (Subtype.val : ↥((marks : Set TriangleDisc.Space)ᶜ) → TriangleDisc.Space)
      (𝓝 (mark i))) := by
  have := neBot_corner i
  have h : Tendsto (fun z => triangulation.faceMap () z)
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (mark i))) := tendsto_comap_iff.2 (tendsto_corner i)
  exact neBot_of_le h

/-- A Weyl image keeps the flags at special points. -/
theorem weyl_disc_iff (w : marks → Equiv.Perm (Fin m)) :
    IsWeylImage w (discSystem Φ) (discSystem Ψ) ↔ Ψ = Φ := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ weyl_disc w⟩
  have := neBot_mark i
  obtain ⟨z, hz⟩ := (h.2 ⟨mark i, mark_mem i⟩).exists
  have := hz.1 (marks_subset_boundary ⟨mark i, mark_mem i⟩)
  simpa [discSystem, constantSystem, markIndex_mark] using this

/-- So at special points the trivial element does not carry the standard flag to its opposite. -/
theorem not_weyl_disc_standard :
    ¬ IsWeylImage (fun _ => 1) (discSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2))
      (discSystem fun _ => ((permGL Fin.revPerm : GL (Fin 2) ℚ) : Flag ℚ 2)) := fun h => by
  have h1 := (weyl_disc_iff _).1 h
  have hb := QuotientGroup.eq.1 (congrFun h1 0) (show id (0 : Fin 2) < id 1 by decide)
  simp [permGL] at hb
  rw [show Fin.revPerm (1 : Fin 2) = id 0 from by decide, Matrix.one_apply_eq] at hb
  exact one_ne_zero hb

/-- A non-example: a rotation does not change the transport. -/
theorem not_rotation_gauge {η : ↥((marks : Set TriangleDisc.Space)ᶜ) → PGL(m, K)}
    {Φ' Ψ' : marks → Flag K m} {x y : ↥((marks : Set TriangleDisc.Space)ᶜ)} (hxy : Joined x y)
    (hη : η x ≠ η y) :
    ¬ IsRotationImage triangulation (constantSystem Φ') (gaugeSystem η Ψ') := by
  rintro ⟨h, -⟩
  obtain ⟨γ⟩ := hxy
  refine hη (mul_inv_eq_one.1 ?_).symm
  rw [← transport_gaugeSystem η Ψ' γ, h, transport_constantSystem]

/-- The dual of three copies of the standard flag of the plane is three copies of the opposite
one. -/
theorem dual_disc_standard :
    IsDualSystem (discSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2))
      (discSystem fun _ => ((permGL Fin.revPerm : GL (Fin 2) ℚ) : Flag ℚ 2)) :=
  dual_constant fun _ => by simpa using isDualFlag_contragredientGL (1 : GL (Fin 2) ℚ)

/-- A non-example: three copies of the standard flag of the plane are not their own dual, though
the local system is trivial. -/
theorem not_dual_disc_self :
    ¬ IsDualSystem (discSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2))
      (discSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2)) := fun h => by
  have := neBot_mark 0
  obtain ⟨z, hz⟩ := (h.2 ⟨mark 0, mark_mem 0⟩).exists
  exact FlagDualitySanity.not_dual_self le_rfl hz

end Disc

/-! ### Punctures -/

section Tetrahedron

open TetrahedralSphere TetrahedralSystem

/-- The punctures are limits of points of the punctured sphere. -/
theorem neBot_puncture (i : Fin 4) :
    NeBot (comap (Subtype.val : ↥((corners : Set TetrahedralSphere.Space)ᶜ) →
      TetrahedralSphere.Space) (𝓝 (corner i))) := by
  obtain ⟨f, k, rfl⟩ : ∃ f k, vertex f k = i := by revert i; decide
  have := neBot_corner k
  exact neBot_of_le (tendsto_comap_iff.2 (tendsto_corner f k) :
    Tendsto (fun z => TetrahedralSphere.triangulation.faceMap f z) _ (comap Subtype.val _))

variable {Φ : Fin 4 → Flag K m}

/-- A Weyl image at punctures: flags in the prescribed positions. -/
theorem weyl_sphere {Ψ : Fin 4 → Flag K m} {w : Fin 4 → Equiv.Perm (Fin m)}
    (h : ∀ i, HasRelativePosition (Φ i) (Ψ i) (w i))
    (hb : ∀ i, corner i ∈ TopManifold.boundary 2 TetrahedralSphere.Space → Ψ i = Φ i) :
    IsWeylImage (fun p => w (cornerIndex p)) (sphereSystem Φ) (sphereSystem Ψ) :=
  ⟨rfl, fun p => Eventually.of_forall fun _ => ⟨fun hp => hb _ (by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 p.2
    have hm : corner i ∈ corners := Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
    obtain rfl : p = ⟨corner i, hm⟩ := Subtype.ext hi.symm
    exact (cornerIndex_corner i hm).symm ▸ hp), fun _ => h _⟩⟩

/-- A non-example: at a puncture the longest element moves every flag. -/
theorem not_weyl_longest_self (hm : 2 ≤ m) :
    ¬ IsWeylImage (fun _ => Fin.revPerm) (sphereSystem Φ) (sphereSystem Φ) := by
  intro h
  have := neBot_puncture 0
  obtain ⟨z, hz⟩ := (h.2 ⟨corner 0, Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩⟩).exists
  have h1 := hz.2 TetrahedralCorner.corner_zero_notMem_boundary
  obtain ⟨g, a, hg, ha, e⟩ := h1
  obtain rfl : a = g * permGL Fin.revPerm := Units.ext (e.trans (mul_permGL g _).symm)
  have hq := QuotientGroup.eq.1 (hg.trans ha.symm)
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hq
  have h10 := hq (show id (⟨0, by omega⟩ : Fin m) < id (Fin.revPerm ⟨0, by omega⟩) by
    show 0 < m - (0 + 1); omega)
  exact one_ne_zero (α := K) ((Matrix.one_apply_eq _).symm.trans h10)

/-- The same for the standard flag of the plane. -/
theorem not_weyl_longest_standard :
    ¬ IsWeylImage (fun _ => Fin.revPerm) (sphereSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2))
      (sphereSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2)) :=
  not_weyl_longest_self le_rfl

/-- With the longest element at the puncture `0` and the identity at the others, the standard
flag there becomes the opposite one. -/
theorem weyl_sphere_example :
    IsWeylImage (fun p => if cornerIndex p = 0 then Fin.revPerm else 1)
      (sphereSystem fun _ => ((1 : GL (Fin m) K) : Flag K m))
      (sphereSystem fun i => if i = 0 then ((permGL Fin.revPerm : GL (Fin m) K) : Flag K m)
        else ((1 : GL (Fin m) K) : Flag K m)) := by
  refine weyl_sphere (w := fun i => if i = 0 then Fin.revPerm else 1) (fun i => ?_) fun i hi => ?_
  · split_ifs
    · exact ⟨1, permGL Fin.revPerm, rfl, rfl, by simp [permGL]⟩
    · exact hasRelativePosition_self _
  · exact if_neg fun (e : i = 0) =>
      TetrahedralCorner.corner_zero_notMem_boundary (e ▸ hi)

/-- A non-example: a cycle at a puncture is not its inverse; the flag spanned successively by
`e (c⁻¹ 0), e (c⁻¹ 1), …` is not in position `c` to the standard flag. -/
theorem not_weyl_sphere_cycle :
    ¬ IsWeylImage (fun p => if cornerIndex p = 0 then finRotate 3 else 1)
      (sphereSystem fun _ => ((1 : GL (Fin 3) ℚ) : Flag ℚ 3))
      (sphereSystem fun i => if i = 0 then ((permGL (finRotate 3)⁻¹ : GL (Fin 3) ℚ) : Flag ℚ 3)
        else ((1 : GL (Fin 3) ℚ) : Flag ℚ 3)) := by
  intro h
  have := neBot_puncture 0
  have hm : corner 0 ∈ corners := Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩
  obtain ⟨z, hz⟩ := (h.2 ⟨corner 0, hm⟩).exists
  have h0 := hz.2 TetrahedralCorner.corner_zero_notMem_boundary
  simp only [sphereSystem, constantSystem, cornerIndex_corner 0 hm, if_pos] at h0
  exact FlagDualitySanity.not_position_inverse h0

/-- A non-example: a rotation leaves the flag at a puncture. -/
theorem rotation_sphere {Ψ : Fin 4 → Flag K m}
    (h : IsRotationImage TetrahedralSphere.triangulation (sphereSystem Φ) (sphereSystem Ψ)) :
    Ψ 0 = Φ 0 := by
  have := neBot_puncture 0
  obtain ⟨z, hz⟩ := (h.2.1 ⟨corner 0, Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
    TetrahedralCorner.corner_zero_notMem_boundary).exists
  have hc := cornerIndex_corner 0 (Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩)
  simp only [sphereSystem, constantSystem] at hz
  exact hc ▸ hz

/-- For instance the standard flag at a puncture is not turned into the opposite one. -/
theorem not_rotation_sphere_standard :
    ¬ IsRotationImage TetrahedralSphere.triangulation
      (sphereSystem fun _ => ((1 : GL (Fin 2) ℚ) : Flag ℚ 2))
      (sphereSystem fun i => if i = 0 then ((permGL Fin.revPerm : GL (Fin 2) ℚ) : Flag ℚ 2)
        else ((1 : GL (Fin 2) ℚ) : Flag ℚ 2)) := fun h => by
  have h0 := rotation_sphere h
  rw [if_pos rfl] at h0
  have hb := QuotientGroup.eq.1 h0 (show id (0 : Fin 2) < id 1 by decide)
  simp [permGL] at hb
  rw [show Fin.revPerm (1 : Fin 2) = id 0 from by decide, Matrix.one_apply_eq] at hb
  exact one_ne_zero hb

end Tetrahedron

/-! ### Monodromy about a puncture -/

section Plane

open SemisimplePuncture

/-- On the punctured plane with monodromy `diag (-1, 1)` the two eigenlines give two framings,
and `σ` carries the first ordering to the ordering `σ`. -/
theorem weyl_plane (σ : Equiv.Perm (Fin 2)) :
    IsWeylImage (fun _ => σ) (system 1) (system σ) :=
  ⟨rfl, fun p => Eventually.of_forall fun _ =>
    ⟨fun hp => absurd (Finset.mem_singleton.1 p.2 ▸ hp) zero_notMem_boundary,
      fun _ => ⟨1, permGL σ, congrArg _ (Units.ext (by simp [permGL])), rfl, by simp [permGL]⟩⟩⟩

/-- There the action is that on the orderings of the eigenlines, and to nothing else: every image
has near the puncture the ordering `σ`. -/
theorem weyl_plane_unique (σ : Equiv.Perm (Fin 2))
    {L' : FramedLocalSystem ℂ 2 UnipotentPuncture.origin}
    (h : IsWeylImage (fun _ => σ) (system 1) L') :
    L'.IsIsomorphic (system σ) :=
  h.isIsomorphic (weyl_plane σ) fun p _ _ hU =>
    (eventually_isEigenframe p hU).mono fun _ hz => ⟨1, hz⟩

/-- In general: where the monodromy about a puncture has eigenlines with different eigenvalues,
an image is spanned by them in the order of `w`, whatever the image. -/
theorem weyl_eigenlines [NeZero 2] {w : P → Equiv.Perm (Fin m)}
    {L L' : FramedLocalSystem K m P} (h : IsWeylImage w L L') (p : P)
    (hp : (p : M) ∉ TopManifold.boundary 2 M) :
    ∃ U ∈ 𝓝 (p : M), ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ g : GL (Fin m) K,
      L.IsEigenframe p U z g → L'.flag p z = ((g * permGL (w p) : GL (Fin m) K) : Flag K m) :=
  h.eventually_flag_eq p hp

/-- With one eigenline only there is nothing to order: the unipotent monodromy leaves the
longest element without an image. -/
theorem not_weyl_unipotent :
    ¬ ∃ L', IsWeylImage (fun _ => Fin.revPerm) UnipotentPuncture.system L' := by
  rintro ⟨L', h⟩
  set o : UnipotentPuncture.origin := ⟨0, Finset.mem_singleton_self 0⟩
  have hne : NeBot (comap (Subtype.val : ↥((UnipotentPuncture.origin : Set ℂ)ᶜ) → ℂ) (𝓝 0)) := by
    refine comap_neBot_iff.2 fun t ht => ?_
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨⟨(ε / 2 : ℝ), by simp [hε.ne']⟩, hεt (by simp [abs_of_pos hε, hε])⟩
  obtain ⟨z, hz, hz'⟩ := ((UnipotentPuncture.eventually_flag_eq L' h.1).and (h.2 o)).exists
  obtain ⟨g, a, hg, ha, e⟩ := hz'.2 zero_notMem_boundary
  obtain rfl : a = g * permGL Fin.revPerm := Units.ext (e.trans (mul_permGL g _).symm)
  have hq := QuotientGroup.eq.1 (hg.trans (ha.trans hz).symm)
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hq
  exact one_ne_zero (α := ℂ) ((Matrix.one_apply_eq _).symm.trans
    (hq (show id (0 : Fin 2) < id (Fin.revPerm 0) by decide)))

end Plane

/-! ### Rotations of any surface -/

section Rotations

open FurtherTheory

variable [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- Every framed local system has a rotation image, and every one is a rotation image. -/
theorem rotation_surjective (L : FramedLocalSystem K m P) :
    (∃ L', IsRotationImage T L L') ∧ ∃ L₀, IsRotationImage T L₀ L :=
  ⟨GarsideBaxter.DonaldsonThomas.exists_isRotationImage T L,
    RotationImage.exists_isRotationImage_preimage L⟩

/-- The rotation is a bijection of the isomorphism classes: two images are isomorphic exactly
when the systems rotated are. -/
theorem rotation_classes {L L' N N' : FramedLocalSystem K m P} (h : IsRotationImage T L L')
    (k : IsRotationImage T N N') : L'.IsIsomorphic N' ↔ L.IsIsomorphic N :=
  ⟨RotationImage.isIsomorphic_of_isRotationImage_right h k,
    RotationImage.isIsomorphic_of_isRotationImage h k⟩

omit [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- With the orientation of all faces reversed the rotation is the inverse one. -/
theorem rotation_mirrored (L L' : FramedLocalSystem K m P) :
    IsRotationImage T.mirrored L' L ↔ IsRotationImage T L L' :=
  RotationImage.isRotationImage_mirrored L L'

/-- A boundary interval lies on one boundary component with both its ends. -/
theorem interval_in_component {f : F} {k : Fin 3} (hb : T.IsBoundaryEdge (T.side f k)) (x : M) :
    ((T.faceMap f (triangleMid k) : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) x ↔
      (GarsideBaxter.DonaldsonThomas.cornerPoint T (f, k) : M) ∈
        connectedComponentIn (TopManifold.boundary 2 M) x) :=
  (RotationImage.mid_mem_component_iff hb x).1

/-- The rotation at a component is a bijection of the isomorphism classes: every system has an
image and is one, and two images are isomorphic exactly when the systems rotated are. -/
theorem component_rotation_classes (x : M) (L : FramedLocalSystem K m P) :
    (∃ L', IsComponentRotationImage T x L L') ∧ (∃ L₀, IsComponentRotationImage T x L₀ L) ∧
      ∀ N L' N', IsComponentRotationImage T x L L' → IsComponentRotationImage T x N N' →
        (L'.IsIsomorphic N' ↔ L.IsIsomorphic N) :=
  ⟨RotationImage.exists_isComponentRotationImage T x L,
    (RotationImage.exists_isComponentRotationImage T.mirrored x L).imp fun L₀ h =>
      (RotationImage.isComponentRotationImage_mirrored x L₀ L).1 h,
    fun _ _ _ h k => ⟨RotationImage.isIsomorphic_of_isComponentRotationImage_right h k,
      RotationImage.isIsomorphic_of_isComponentRotationImage h k⟩⟩

/-- Rotations at two components commute. -/
theorem component_rotation_commute {L L₁ L₂ N₁ N₂ : FramedLocalSystem K m P} {x y : M}
    (hxy : connectedComponentIn (TopManifold.boundary 2 M) x ∩
      connectedComponentIn (TopManifold.boundary 2 M) y = ∅)
    (h₁ : IsComponentRotationImage T x L L₁) (h₂ : IsComponentRotationImage T y L₁ L₂)
    (k₁ : IsComponentRotationImage T y L N₁) (k₂ : IsComponentRotationImage T x N₁ N₂) :
    L₂.IsIsomorphic N₂ :=
  RotationImage.componentRotation_commute hxy h₁ h₂ k₁ k₂

/-- The rotation is the product of the rotations at the components with special points. -/
theorem component_rotation_product {N : ℕ} (x : ℕ → M) (S : ℕ → FramedLocalSystem K m P)
    (hS : ∀ n < N, IsComponentRotationImage T (x n) (S n) (S (n + 1)))
    (hdisj : ∀ i < N, ∀ j < N, i ≠ j → ∀ y,
      y ∈ connectedComponentIn (TopManifold.boundary 2 M) (x i) →
        y ∉ connectedComponentIn (TopManifold.boundary 2 M) (x j))
    (hcov : ∀ p : P, (p : M) ∈ TopManifold.boundary 2 M →
      ∃ i < N, (p : M) ∈ connectedComponentIn (TopManifold.boundary 2 M) (x i)) :
    IsRotationImage T (S 0) (S N) :=
  RotationImage.isRotationImage_of_components x S hS hdisj hcov

omit [CompactSpace M] in
/-- Where the boundary is connected, the rotation at it is the whole rotation. -/
theorem component_rotation_connected {L L' : FramedLocalSystem K m P} {x : M}
    (hx : connectedComponentIn (TopManifold.boundary 2 M) x = TopManifold.boundary 2 M) :
    IsComponentRotationImage T x L L' ↔ IsRotationImage T L L' :=
  RotationImage.isComponentRotationImage_iff_isRotationImage hx

end Rotations

/-- Two triangulations whose faces preserve one orientation of the surface give the same
rotation. -/
theorem rotation_independent {g b : ℕ} (hM : Surface.IsOfType M g b 0) {F F' E E' : Type*}
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
    {D : Type u} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D} {o : TopManifold.Orientation 2 M}
    {χ : F → D → ↥((P : Set M)ᶜ)} {χ' : F' → D → ↥((P : Set M)ᶜ)}
    (hχ : T.IsFaceMapFamily τ χ) (hχ' : T'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) Set.univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) Set.univ)
    (L L' : FramedLocalSystem K m P) : IsRotationImage T L L' ↔ IsRotationImage T' L L' :=
  FurtherTheory.RotationImage.isRotationImage_iff_of_alike hM hχ hχ' ho ho' L L'

/-! ### The square -/

section Square

open FurtherTheory

variable {Φ Ψ : Fin 4 → Flag K m}

/-- With four special points each flag moves to the next one clockwise, whichever of the two
diagonals cuts the square. -/
theorem rotation_square :
    (IsRotationImage Square.triangulation (Square.system Φ) (Square.system Ψ) ↔
        ∀ j, Ψ j = Φ (j + 1)) ∧
      (IsRotationImage Square.otherDiagonal (Square.system Φ) (Square.system Ψ) ↔
        ∀ j, Ψ j = Φ (j + 1)) ∧
      Square.otherDiagonal.edgeSet 4 ≠ Square.triangulation.edgeSet 4 :=
  ⟨Square.isRotationImage_iff, Square.isRotationImage_otherDiagonal_iff,
    Square.edgeSet_otherDiagonal_ne⟩

/-- The clockwise quarter turn pushes a system forward to its rotation image. -/
theorem rotation_square_pushforward :
    IsRotationImage Square.triangulation (Square.system Φ)
      ((Square.system Φ).pushforward Square.quarterTurn Square.quarterTurn_mem) := by
  rw [Square.pushforward_quarterTurn]
  exact Square.isRotationImage_iff.2 fun _ => rfl

/-- Non-examples: neither the counterclockwise step, nor two steps, nor none is a rotation. -/
theorem not_rotation_square :
    ¬ IsRotationImage Square.triangulation (Square.system Square.oneOff)
        (Square.system fun j => Square.oneOff (j - 1)) ∧
      ¬ IsRotationImage Square.triangulation (Square.system Square.oneOff)
        (Square.system fun j => Square.oneOff (j + 2)) ∧
      ¬ IsRotationImage Square.triangulation (Square.system Square.oneOff)
        (Square.system Square.oneOff) :=
  ⟨fun h => Square.oneOff_ne (j := 2) (by decide) (Square.isRotationImage_iff.1 h 1).symm,
    fun h => Square.oneOff_ne (j := 3) (by decide) (Square.isRotationImage_iff.1 h 2).symm,
    fun h => Square.oneOff_ne (j := 1) (by decide) (Square.isRotationImage_iff.1 h 0).symm⟩

/-- For instance one line that differs from the other three moves on by one corner. -/
theorem rotation_square_oneOff :
    IsRotationImage Square.triangulation (Square.system Square.oneOff)
      (Square.system fun j => Square.oneOff (j + 1)) :=
  Square.isRotationImage_iff.2 fun _ => rfl

/-- At its only boundary circle the rotation is the whole one. -/
theorem component_rotation_square {x : Square.Space}
    (hx : x ∈ TopManifold.boundary 2 Square.Space) :
    IsComponentRotationImage Square.triangulation x (Square.system Φ) (Square.system Ψ) ↔
      ∀ j, Ψ j = Φ (j + 1) :=
  Square.isComponentRotationImage_iff hx

/-- At an interior point no flag moves. -/
theorem component_rotation_interior {x : Square.Space}
    (hx : x ∉ TopManifold.boundary 2 Square.Space) :
    IsComponentRotationImage Square.triangulation x (Square.system Φ) (Square.system Ψ) ↔ Ψ = Φ :=
  Square.isComponentRotationImage_interior_iff hx

/-- So at the middle the unrotated flags are an image and the shifted ones are none. -/
theorem component_rotation_middle :
    IsComponentRotationImage Square.triangulation Square.centre (Square.system Square.oneOff)
        (Square.system Square.oneOff) ∧
      ¬ IsComponentRotationImage Square.triangulation Square.centre (Square.system Square.oneOff)
        (Square.system fun j => Square.oneOff (j + 1)) :=
  ⟨(component_rotation_interior Square.centre_notMem_boundary).2 rfl, fun h =>
    Square.oneOff_ne (j := 1) (by decide)
      (congrFun ((component_rotation_interior Square.centre_notMem_boundary).1 h) 0)⟩

/-- For instance at the circle through the corner `0` one differing line moves on by one. -/
theorem component_rotation_square_oneOff :
    IsComponentRotationImage Square.triangulation (Square.corner 0) (Square.system Square.oneOff)
      (Square.system fun j => Square.oneOff (j + 1)) :=
  (component_rotation_square (Square.corner_mem_boundary ⟨_, Square.corner_mem 0⟩)).2 fun _ => rfl

/-- A non-example: shears that fix every flag are another local system, so no image. -/
theorem not_rotation_square_sheared :
    ¬ IsRotationImage Square.triangulation
      (Square.system fun _ => ((1 : GL (Fin 2) ℂ) : Flag ℂ 2)) Square.shearedSystem := by
  rintro ⟨h, -⟩
  have e := congrArg (fun ρ => transport ρ ((trianglePath triangleCentre (triangleMid 0)).map
    (Square.triangulation.faceC 0).continuous)) h
  simp only [Square.transport_shearedSystem] at e
  refine UnipotentPuncture.shift_ne_one ?_ (e.trans (transport_constantSystem _ _))
  show ((Square.sign 0 * (2 * sideAt 0 (1 / 2) 0 - 1) : ℝ) : ℂ) -
    ((Square.sign 0 * (2 * (1 / 3) - 1) : ℝ) : ℂ) ≠ 0
  simp [Square.sign, sideAt]
  norm_num

end Square

/-! ### The annulus -/

section Annulus

variable (φ : Multiplicative ℂ →* PGL(m, K)) {Φ Ψ : Fin 2 → Flag K m}

/-- With one special point on each circle the flag is multiplied by the monodromy of the turn
that is clockwise on the outer circle and counterclockwise on the inner one. -/
theorem rotation_annulus :
    IsRotationImage FramingActionsAnnulus.triangulation (FramingActionsAnnulus.system φ Φ)
        (FramingActionsAnnulus.system φ Ψ) ↔
      Ψ 0 = φ (.ofAdd (-(2 * Real.pi * Complex.I))) • Φ 0 ∧
      Ψ 1 = φ (.ofAdd (2 * Real.pi * Complex.I)) • Φ 1 :=
  FramingActionsAnnulus.isRotationImage_iff φ

/-- The rotation at one circle turns the flag there and leaves that on the other. -/
theorem component_rotation_annulus :
    (IsComponentRotationImage FramingActionsAnnulus.triangulation (FramingActionsAnnulus.mark 0)
        (FramingActionsAnnulus.system φ Φ) (FramingActionsAnnulus.system φ Ψ) ↔
      Ψ 0 = φ (.ofAdd (-(2 * Real.pi * Complex.I))) • Φ 0 ∧ Ψ 1 = Φ 1) ∧
    (IsComponentRotationImage FramingActionsAnnulus.triangulation (FramingActionsAnnulus.mark 1)
        (FramingActionsAnnulus.system φ Φ) (FramingActionsAnnulus.system φ Ψ) ↔
      Ψ 1 = φ (.ofAdd (2 * Real.pi * Complex.I)) • Φ 1 ∧ Ψ 0 = Φ 0) := by
  constructor <;> rw [FramingActionsAnnulus.isComponentRotationImage_iff] <;>
    simp [Fin.forall_fin_two, and_comm]

/-- The shear `u` and the vertical line: the clockwise shear is a rotation, the counterclockwise
one is none, and the rotation at one circle is not the whole rotation. -/
theorem rotation_annulus_shear :
    let e : Flag ℂ 2 := ((permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2)
    let u : ℂ → Flag ℂ 2 := fun c => UnipotentPuncture.shift (.ofAdd c) • e
    let c : ℂ := 2 * Real.pi * Complex.I
    IsRotationImage FramingActionsAnnulus.triangulation
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![e, e])
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![u (-c), u c]) ∧
      ¬ IsRotationImage FramingActionsAnnulus.triangulation
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![e, e])
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![u c, u (-c)]) ∧
      ¬ IsRotationImage FramingActionsAnnulus.triangulation
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![e, e])
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![u (-c), e]) := by
  intro e u c
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  refine ⟨(rotation_annulus _).2 ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
  · have hc' : c ≠ -c := fun he => hc (by linear_combination he / 2)
    exact FramingActionsAnnulus.shift_smul_ne hc' ((rotation_annulus _).1 h).1
  · refine FramingActionsAnnulus.shift_smul_ne hc ?_
    refine ((rotation_annulus _).1 h).2.symm.trans ?_
    rw [ofAdd_zero, map_one, one_smul]
    rfl

/-- At the outer circle alone the clockwise shear is an image, and the whole rotation is none. -/
theorem component_rotation_annulus_shear :
    let e : Flag ℂ 2 := ((permGL Fin.revPerm : GL (Fin 2) ℂ) : Flag ℂ 2)
    let u : ℂ → Flag ℂ 2 := fun c => UnipotentPuncture.shift (.ofAdd c) • e
    let c : ℂ := 2 * Real.pi * Complex.I
    IsComponentRotationImage FramingActionsAnnulus.triangulation (FramingActionsAnnulus.mark 0)
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![e, e])
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![u (-c), e]) ∧
      ¬ IsComponentRotationImage FramingActionsAnnulus.triangulation (FramingActionsAnnulus.mark 0)
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![e, e])
        (FramingActionsAnnulus.system UnipotentPuncture.shift ![u (-c), u c]) := by
  intro e u c
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  refine ⟨(component_rotation_annulus _).1.2 ⟨rfl, rfl⟩, fun h => ?_⟩
  refine FramingActionsAnnulus.shift_smul_ne hc ?_
  refine ((component_rotation_annulus _).1.1 h).2.trans ?_
  rw [ofAdd_zero, map_one, one_smul]
  rfl

end Annulus

/-! ### The action of the product of the Weyl groups -/

/-- Reordering an eigenframe gives an eigenframe of the image, with the eigenvalues reordered. -/
theorem eigenframe_image {L L' : FramedLocalSystem K m P} (hs : L'.localSystem = L.localSystem)
    {p : P} {U : Set M} {z : ↥((P : Set M)ᶜ)} {g : GL (Fin m) K} {σ : Equiv.Perm (Fin m)}
    (hg : L.IsEigenframe p U z g)
    (hf : L'.flag p z = ((g * permGL σ : GL (Fin m) K) : Flag K m)) :
    L'.IsEigenframe p U z (g * permGL σ) := by
  obtain ⟨-, γ, d, hγ, hd, ht⟩ := hg
  refine ⟨hf, γ, fun i => d (σ i), hγ, hd.comp σ.injective, ?_⟩
  have e : diagonalGL d * permGL σ = permGL σ * diagonalGL fun i => d (σ i) := by
    refine Units.ext ?_
    ext i j
    rw [mul_permGL, Units.val_mul, coe_diagonalGL, coe_diagonalGL]
    simp [permGL, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.submatrix_apply]
    by_cases h : i = σ j
    · subst h; simp
    · simp [h]
  rw [hs, ht]
  congr 1
  rw [_root_.mul_inv_rev, mul_assoc g (permGL σ), ← e]
  group

/-- **The composition law.** Where the monodromy about each puncture is regular semisimple, an
image under `w` followed by an image under `v` is an image under the product `w * v`, puncture by
puncture. -/
theorem weyl_comp [NeZero 2] {w v : P → Equiv.Perm (Fin m)} {L L' L'' : FramedLocalSystem K m P}
    (h : IsWeylImage w L L') (h' : IsWeylImage v L' L'')
    (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M → ∀ U ∈ 𝓝 (p : M),
      ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∃ g, L.IsEigenframe p U z g) :
    IsWeylImage (fun p => w p * v p) L L'' := by
  refine ⟨h'.1.trans h.1, fun p => ?_⟩
  by_cases hp : (p : M) ∈ TopManifold.boundary 2 M
  · exact ((h.2 p).and (h'.2 p)).mono fun z hz =>
      ⟨fun _ => (hz.2.1 hp).trans (hz.1.1 hp), fun hn => absurd hp hn⟩
  obtain ⟨U, hU, h1⟩ := h.eventually_flag_eq p hp
  obtain ⟨U', hU', h2⟩ := h'.eventually_flag_eq p hp
  filter_upwards [h1, h2, hreg p hp (U ∩ U') (inter_mem hU hU')] with z h1 h2 ⟨g, hF, γ, d, hγ,
    hd, ht⟩
  refine ⟨fun hb => absurd hb hp, fun _ => ?_⟩
  have e1 := h1 g ⟨hF, γ, d, fun t => (hγ t).1, hd, ht⟩
  have e2 := h2 _ (eigenframe_image h.1 ⟨hF, γ, d, fun t => (hγ t).2, hd, ht⟩ e1)
  refine ⟨g, g * permGL (w p) * permGL (v p), hF.symm, e2.symm, ?_⟩
  rw [mul_permGL, mul_permGL, Matrix.submatrix_submatrix]
  rfl

/-- The actions at different punctures commute: two composites of commuting elements give
isomorphic systems. -/
theorem weyl_commute [NeZero 2] {w v : P → Equiv.Perm (Fin m)}
    {L L' L'' N' N'' : FramedLocalSystem K m P} (hwv : ∀ p, Commute (w p) (v p))
    (h : IsWeylImage w L L') (h' : IsWeylImage v L' L'') (k : IsWeylImage v L N')
    (k' : IsWeylImage w N' N'')
    (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M → ∀ U ∈ 𝓝 (p : M),
      ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∃ g, L.IsEigenframe p U z g) :
    L''.IsIsomorphic N'' := by
  have e := weyl_comp k k' hreg
  rw [← funext fun p => (hwv p).eq] at e
  exact (weyl_comp h h' hreg).isIsomorphic e hreg

end FockGoncharov.FramingActionsSanity
