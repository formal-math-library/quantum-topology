import Canon.Lemmas.ClassicalLanglands.ChernClass.Criterion
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic

/-!
# A residue criterion for a non-zero first Chern class

On two affine frames of a line bundle with change of frame `g` on an affine open `W` inside both,
the vanishing of the class makes `P (log g)` a difference of functions regular on the two sides
plus a value of `P`, as quasi-coherent modules have no cohomology on affine opens. So a functional
on the functions of `W` that kills the latter and not `P (log g)`, such as a residue, shows that
the class is non-zero.

* `ClassicalLanglands.exists_of_chernClass_eq_zero_of_affine`: the criterion.
* `ClassicalLanglands.chernClass_ne_zero_of_residue`: the form with a functional.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra sectionOperatorsRing

/-- A short exact sequence starting with `O_X` is exact on sections over an affine open. -/
theorem exists_preimage_of_isAffineOpen
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (e : S.X₁ = structureModule X) {U : X.left.Opens} (hU : IsAffineOpen U)
    (s : S.X₃.val.obj (op U)) : ∃ r, S.g.val.app (op U) r = s := by
  have hq : ((Semipurity.underlyingModule
      (structureToDifferentialOperatorSheaf X)).obj S.X₁).IsQuasicoherent := by
    rw [e]
    exact (DModule.structureSheaf X).property
  exact Scheme.Modules.app_surjective_of_openCohomology_eq_zero
    (Semipurity.shortExact_restrictScalars (structureToDifferentialOperatorSheaf X) hS)
    (fun a => @Scheme.Modules.isAcyclicOn_of_isAffineOpen _ _ hq _ hU 0 a) s

variable [CharZero k] {X} {L : X.left.Modules}

section Data

variable {I Q : SheafOfModules.{u} (differentialOperatorSheaf X)} {ι : structureModule X ⟶ I}
  {p : I ⟶ Q} {w : ι ≫ p = 0} {φ : logExtension X L ⟶ I}
  {q : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ Q}

/-- On an affine open the map differs from a function by the action. -/
theorem exists_side_of_isAffineOpen (hS : (ShortComplex.mk ι p w).ShortExact)
    (hg : φ ≫ p = logExtensionToAugmentation X L ≫ augmentationInclusion X ≫ q)
    {U : X.left.Opens} (hU : IsAffineOpen U) (z : logExtensionSections X L U) :
    ∃ (a : Γ(X.left, U)) (i : I.val.obj (op U)),
      φ.val.app (op U) z = ι.val.app (op U) a + act z.1.2 i ∧
        p.val.app (op U) i = q.val.app (op U) (operatorsOne X U) := by
  obtain ⟨i, hi⟩ := exists_preimage_of_isAffineOpen X hS rfl hU
    (q.val.app (op U) (operatorsOne X U))
  obtain ⟨a, ha⟩ := exists_of_app_eq_zero X hS U (φ.val.app (op U) z - act z.1.2 i) (by
    show p.val.app (op U) (φ.val.app (op U) z - act z.1.2 i) = 0
    rw [map_sub, sub_eq_zero]
    refine (congrArg (fun m => m.val.app (op U) z) hg).trans ?_
    refine Eq.trans ?_ ((map_smul (p.val.app (op U)).hom _ i).symm)
    refine Eq.trans ?_ (congrArg (act z.1.2) hi.symm)
    refine Eq.trans ?_ (map_smul (q.val.app (op U)).hom _ (operatorsOne X U))
    exact congrArg (q.val.app (op U)) (mul_one z.1.2).symm)
  exact ⟨a, i, eq_add_of_sub_eq ha.symm, hi⟩

end Data

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- If the class vanishes, then for operators `P`, `P'` killing `1` on the two sides with
`P = R P'` on the overlap, `P (log g)` is `a - R b + P h` with `a`, `b` regular on the sides. -/
theorem exists_of_chernClass_eq_zero_of_affine (hL : HasFrames L) (h0 : chernClass X L hL = 0)
    (c d : Frame L ⊤) (W : X.left.affineOpens) (hWc : W.1 ≤ c.support.1) (hWd : W.1 ≤ d.support.1)
    (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE hWd).op d.vec =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE hWc).op c.vec)
    (P : differentialOperatorsOn X c.support.1) (hP : P ∈ augmentationSections X c.support.1)
    (P' : differentialOperatorsOn X d.support.1) (hP' : P' ∈ augmentationSections X d.support.1)
    (R : differentialOperatorsOn X W.1)
    (hR : restrictOperators X hWc P = R * restrictOperators X hWd P') :
    ∃ (a : Γ(X.left, c.support.1)) (b : Γ(X.left, d.support.1)) (h : Γ(X.left, W.1)),
      logDerivative g (operatorAt P W hWc) = restrictSections X hWc a -
        R.1 ⟨W.1, le_rfl⟩ (restrictSections X hWd b) + P.1 ⟨W.1, hWc⟩ h := by
  obtain ⟨I, Q, ι, p, w, hS, φ, q, hf, hgφ⟩ := exists_injective_data X L hL h0
  let c₀ : Frame L c.support.1 := Frame.mk c.support le_rfl c.vec c.isFrame
  let d₀ : Frame L d.support.1 := Frame.mk d.support le_rfl d.vec d.isFrame
  obtain ⟨z, hz⟩ : ∃ z : logExtensionSections X L c.support.1,
      z.1.2 = restrictOperators X (le_refl c.support.1) P := exists_logExtension_lift c₀ P hP
  obtain ⟨z', hz'⟩ : ∃ z : logExtensionSections X L d.support.1,
      z.1.2 = restrictOperators X (le_refl d.support.1) P' := exists_logExtension_lift d₀ P' hP'
  obtain ⟨a, i, e, hi⟩ := exists_side_of_isAffineOpen hS hgφ c.support.2 z
  obtain ⟨b, j, e', hj⟩ := exists_side_of_isAffineOpen hS hgφ d.support.2 z'
  let u : logExtensionSections X L W.1 := restrictLogExtension X L hWc z
  let v : logExtensionSections X L W.1 := restrictLogExtension X L hWd z'
  have hu : u.1.2 = restrictOperators X hWc P :=
    (congrArg (restrictOperators X hWc) hz).trans rfl
  have hv : v.1.2 = restrictOperators X hWd P' :=
    (congrArg (restrictOperators X hWd) hz').trans rfl
  have ev : φ.val.app (op W.1) (R • v) =
      ι.val.app (op W.1) (R.1 ⟨W.1, le_rfl⟩ (restrictSections X hWd b)) +
        act (R • v).1.2 (I.val.map (homOfLE hWd).op j) := by
    refine ((φ.val.app (op W.1)).hom.map_smul
      (show (differentialOperatorSheaf X).obj.obj (op W.1) from R) v).trans ?_
    refine (congrArg (act R) (map_side hWd z' b j e')).trans ?_
    refine (smul_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact ((ι.val.app (op W.1)).hom.map_smul
        (show (differentialOperatorSheaf X).obj.obj (op W.1) from R)
        (restrictSections X hWd b)).symm
    · exact (mul_smul _ _ _).symm
  have hiW : ∀ {U : X.left.Opens} (hU : W.1 ≤ U) (i : I.val.obj (op U)),
      p.val.app (op U) i = q.val.app (op U) (operatorsOne X U) →
      p.val.app (op W.1) (I.val.map (homOfLE hU).op i) =
        q.val.app (op W.1) (operatorsOne X W.1) := fun hU i hi =>
    (PresheafOfModules.naturality_apply p.val (homOfLE hU).op i).trans
      ((congrArg (Q.val.map (homOfLE hU).op) hi).trans
        (PresheafOfModules.naturality_apply q.val (homOfLE hU).op _).symm)
  obtain ⟨h, hδ⟩ := exists_overlap hL hS hf (le_refl W.1) (le_refl W.1) u (R • v)
    (congrArg (restrictOperators X (le_refl W.1)) (hu.trans (hR.trans
      (congrArg (R * ·) hv).symm)))
    (restrictSections X hWc a) (I.val.map (homOfLE hWc).op i) (map_side hWc z a i e)
    (hiW hWc i hi) (R.1 ⟨W.1, le_rfl⟩ (restrictSections X hWd b))
    (I.val.map (homOfLE hWd).op j) ev (hiW hWd j hj)
  let cW : Frame L W.1 := c.restrict W hWc le_rfl
  let dW : Frame L W.1 := d.restrict W hWd le_rfl
  let fc : Γ(X.left, c.support.1) := (z.1.1 c₀).fn
  let fd : Γ(X.left, d.support.1) := (z'.1.1 d₀).fn
  have hc : (u.1.1 cW).fn = restrictSections X hWc fc :=
    logExtensionSections_restrict z.2 c₀ (c.restrict W hWc hWc) hWc rfl
  have hd : (v.1.1 dW).fn = restrictSections X hWd fd :=
    logExtensionSections_restrict z'.2 d₀ (d.restrict W hWd hWd) hWd rfl
  let uc : Γ(X.left, W.1) := (u.1.1 cW).fn
  let vc : Γ(X.left, W.1) := (v.1.1 cW).fn
  let vd : Γ(X.left, W.1) := (v.1.1 dW).fn
  have hu' : uc = restrictSections X hWc fc := hc
  have hv' : vd = restrictSections X hWd fd := hd
  have htr : vd = vc + logDerivative g (operatorAt v.1.2 W le_rfl) :=
    (logExtensionSections_transition v.2 cW dW le_rfl g
      (hg.trans (congrArg _ (map_map_sections hWc le_rfl c.vec).symm))).trans
      (congrArg (· + _) (restrictSections_self X W.1 _))
  have hlog : logDerivative g (operatorAt P W hWc) =
      R.1 ⟨W.1, le_rfl⟩ (logDerivative g (operatorAt v.1.2 W le_rfl)) := by
    rw [show operatorAt P W hWc = operatorAt R W le_rfl * operatorAt v.1.2 W le_rfl from
      Subtype.ext (congrArg (fun S : differentialOperatorsOn X W.1 => S.1 ⟨W.1, le_rfl⟩)
        (hR.trans (congrArg (R * ·) hv).symm))]
    exact logDerivative_mul_of_apply_one_eq_zero g _ _ (v.2.1 ⟨W.1, le_rfl⟩)
  have hval : uc - R.1 ⟨W.1, le_rfl⟩ vc =
      restrictSections X hWc a - R.1 ⟨W.1, le_rfl⟩ (restrictSections X hWd b) +
        P.1 ⟨W.1, hWc⟩ h := by
    have hP0 : u.1.2.1 ⟨W.1, le_rfl⟩ h = P.1 ⟨W.1, hWc⟩ h := by rw [hu]; rfl
    rw [← hP0]
    exact (congrArg (fun s : logExtensionSections X L W.1 => (s.1.1 cW).fn) hδ).trans
      ((restrictSections_self X _ _).trans (congrArg₂ (fun x y => x - y + _)
        (restrictSections_self X _ _) (restrictSections_self X _ _)))
  refine ⟨a - fc, b - fd, h, ?_⟩
  rw [map_sub, map_sub, map_sub, ← hu', ← hv', htr, map_add, ← hlog]
  linear_combination (norm := abel) hval

/-- A functional on the overlap that kills regular functions of the first side, their images from
the second side and the values of `P`, but not `P (log g)`, shows that the class is non-zero. -/
theorem chernClass_ne_zero_of_residue (hL : HasFrames L)
    (c d : Frame L ⊤) (W : X.left.affineOpens) (hWc : W.1 ≤ c.support.1) (hWd : W.1 ≤ d.support.1)
    (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE hWd).op d.vec =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE hWc).op c.vec)
    (P : differentialOperatorsOn X c.support.1) (hP : P ∈ augmentationSections X c.support.1)
    (P' : differentialOperatorsOn X d.support.1) (hP' : P' ∈ augmentationSections X d.support.1)
    (R : differentialOperatorsOn X W.1)
    (hR : restrictOperators X hWc P = R * restrictOperators X hWd P')
    (res : Γ(X.left, W.1) →+ k) (hc : ∀ a, res (restrictSections X hWc a) = 0)
    (hd : ∀ b, res (R.1 ⟨W.1, le_rfl⟩ (restrictSections X hWd b)) = 0)
    (hW : ∀ h, res (P.1 ⟨W.1, hWc⟩ h) = 0)
    (hlog : res (logDerivative g (operatorAt P W hWc)) ≠ 0) :
    chernClass X L hL ≠ 0 := fun h0 => by
  obtain ⟨a, b, h, e⟩ :=
    exists_of_chernClass_eq_zero_of_affine hL h0 c d W hWc hWd g hg P hP P' hP' R hR
  refine hlog ?_
  rw [e, map_add, map_sub, hc, hd, hW, sub_zero, add_zero]

end ClassicalLanglands
