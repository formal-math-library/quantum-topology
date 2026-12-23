import Canon.Lemmas.BandInsulator.SystemRealize

/-!
# Phases modulo odd involutions are the classes of graded bundles of the torus

The graded band of a system and the system of a band with a Hermitian gradation induce inverse
homomorphisms.

## Main results

* `AltlandZirnbauer.PhasesModOdd.exists_addEquiv_moduleClasses`: the isomorphism, which sends a
  system to any of its Bloch transforms.
-/

noncomputable section

open KTheory Matrix Bundle AltlandZirnbauer

namespace KTheory

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Equal bands with equal fields have isomorphic graded bundles. -/
lemma BandFrame.graded_iso_of_eq {B B' : BandFrame τ n} (hB : B = B')
    {A A' : τ.space → Matrix n n ℂ} (e : A = A') {hA : B.IsOddField A}
    {hs : ∀ x, A x * A x = B.P x} {hA' : B'.IsOddField A'} {hs' : ∀ x, A' x * A' x = B'.P x} :
    (B.graded hA hs).Iso (B'.graded hA' hs') := by
  subst hB e
  exact ⟨_, TwistedBundle.IsIsoMap.refl _, fun _ _ => rfl⟩

/-- An isomorphism of graded bands is an intertwiner of the fields. -/
lemma BandFrame.exists_of_graded_iso {B : BandFrame τ n} {B' : BandFrame τ m}
    {A : τ.space → Matrix n n ℂ} {A' : τ.space → Matrix m m ℂ} {hA : B.IsOddField A}
    {hs : ∀ x, A x * A x = B.P x} {hA' : B'.IsOddField A'} {hs' : ∀ x, A' x * A' x = B'.P x}
    (h : (B.graded hA hs).Iso (B'.graded hA' hs')) :
    ∃ (R : τ.space → Matrix m n ℂ) (R' : τ.space → Matrix n m ℂ), B.Intertwines B' R ∧
      (∀ x, FreeFermion.RangeInverse (B.P x) (B'.P x) (R x) (R' x)) ∧
      ∀ x, A' x * R x = R x * A x := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨R, R', hR, -, hri, hRf⟩ := exists_of_isIsoMap hf
  refine ⟨R, R', hR, hri, fun x => Matrix.ext_of_mulVec_single fun i => ?_⟩
  rw [← hR.mul_proj x, ← hA.proj_mul x, Matrix.mul_assoc (R x) (B.P x),
    ← Matrix.mul_assoc (B.P x) (B.P x), B.idem, hA.proj_mul x, ← hA.mul_proj x]
  simp only [← mulVec_mulVec]
  let v : B.twisted.bundle.E x := (B.P x).mulVecLin.rangeRestrict (Pi.single i 1)
  show A' x *ᵥ (R x *ᵥ v.1) = R x *ᵥ (A x *ᵥ v.1)
  rw [hRf x v, show A x *ᵥ v.1 = ((B.gradation hA hs).toFun x v).1 from rfl, hRf, hg]
  rfl

/-- Band models of the summands model a direct sum of graded bundles. -/
lemma GradedTwistedBundle.iso_sum {B : BandFrame τ n} {B' : BandFrame τ m}
    {P Q R : GradedTwistedBundle τ (.trivial τ)} (h : P.IsDirectSum Q R)
    {A : τ.space → Matrix n n ℂ}
    {hA : B.IsOddField A} {hs : ∀ x, A x * A x = B.P x} {D : τ.space → Matrix m m ℂ}
    {hD : B'.IsOddField D} {kD : ∀ x, D x * D x = B'.P x}
    (hQ : Q.Iso (B.graded hA hs)) (hR : R.Iso (B'.graded hD kD))
    {h₁ : ∀ x, fromBlocks (A x) 0 0 (D x) * fromBlocks (A x) 0 0 (D x) = (B.sum B').P x} :
    P.Iso ((B.sum B').graded (hA.sum hD) h₁) := by
  obtain ⟨s, hs₀, hsa⟩ := Supplements.isDirectSum_iff.1 h
  obtain ⟨a, ha, ha₁⟩ := hQ
  obtain ⟨b, hb, hb₁⟩ := hR
  obtain ⟨f, hf, hg, -⟩ := GradationTriple.iso_sum
    (P := ⟨P.toTwistedBundle, P.grading, P.grading⟩)
    (Q := ⟨Q.toTwistedBundle, Q.grading, Q.grading⟩)
    (R := ⟨R.toTwistedBundle, R.grading, R.grading⟩) (B := B) (B' := B')
    (hA := hA) (hs := hs) (hA' := hA) (hs' := hs) (hD := hD) (kD := kD) (hD' := hD) (kD' := kD)
    (h₁ := h₁) (h₂ := h₁) ⟨s, hs₀, hsa, hsa⟩ ⟨a, ha, ha₁, ha₁⟩ ⟨b, hb, hb₁, hb₁⟩
  exact ⟨f, hf, hg⟩

/-- A graded band with renamed basis is isomorphic to it. -/
lemma BandFrame.graded_iso_reindex (B : BandFrame τ n) (e : n ≃ m) {A : τ.space → Matrix n n ℂ}
    (hA : B.IsOddField A) (hs : ∀ x, A x * A x = B.P x)
    {hs' : ∀ x, (A x).submatrix e.symm e.symm * (A x).submatrix e.symm e.symm =
      (B.reindex e).P x} :
    (B.graded hA hs).Iso ((B.reindex e).graded (hA.reindex e) hs') := by
  obtain ⟨f, hf, hfv⟩ := B.exists_reindex_iso e
  refine ⟨f, hf, fun x v => Subtype.ext ?_⟩
  show (f x _).1 = (A x).submatrix e.symm e.symm *ᵥ (f x v).1
  rw [hfv, hfv, submatrix_mulVec_equiv]
  simp [Function.comp_assoc]
  rfl

/-- An intertwiner of bands intertwines the bands of their systems. -/
lemma BandFrame.Intertwines.latticeSystem {d : ℕ} {σ : LatticeSymmetry d} {N M : ℕ}
    {B : BandFrame σ.twist (Fin N)} {B' : BandFrame σ.twist (Fin M)}
    {W : σ.twist.space → Matrix (Fin M) (Fin N) ℂ} (h : B.Intertwines B' W) :
    B.latticeSystem.bandFrame.Intertwines B'.latticeSystem.bandFrame W := by
  rw [bandFrame_latticeSystem, bandFrame_latticeSystem]
  exact h

end KTheory

namespace AltlandZirnbauer.PhasesModOdd

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The class `x` is the phase of the system of a band model of `T` with a Hermitian field. -/
def Realizes (T : GradedTwistedBundle σ.twist (.trivial _)) (x : PhasesModOdd σ) : Prop :=
  ∃ (N : ℕ) (B : BandFrame σ.twist (Fin N)) (A : σ.twist.space → Matrix (Fin N) (Fin N) ℂ)
    (hA : B.IsSign A), T.Iso (B.graded hA.odd hA.sq) ∧
      x = mk (BandFrame.crystallineSystem hA.isGapped)

/-- Isomorphic graded bands with Hermitian fields give systems with one phase. -/
theorem mk_crystallineSystem_of_iso {N M : ℕ} {B : BandFrame σ.twist (Fin N)}
    {B' : BandFrame σ.twist (Fin M)} {A : σ.twist.space → Matrix (Fin N) (Fin N) ℂ}
    {A' : σ.twist.space → Matrix (Fin M) (Fin M) ℂ} (hA : B.IsSign A) (hA' : B'.IsSign A')
    (h : (B.graded hA.odd hA.sq).Iso (B'.graded hA'.odd hA'.sq)) :
    mk (BandFrame.crystallineSystem hA.isGapped) =
      mk (BandFrame.crystallineSystem hA'.isGapped) := by
  obtain ⟨R, R', hR, hri, hc⟩ := BandFrame.exists_of_graded_iso h
  refine GappedSystem.mk_eq_of_intertwines (P := BandFrame.crystallineSystem hA.isGapped)
    (Q := BandFrame.crystallineSystem hA'.isGapped)
    (W := fun x => FreeFermion.polar (B.P x) (B'.P x) (R x)) (hR.polar hri).latticeSystem
    (fun x => (hri x).conjTranspose_mul_polar.trans (B.latticeSystem_projMatrix x).symm)
    (fun x => (hri x).polar_mul_conjTranspose.trans (B'.latticeSystem_projMatrix x).symm)
    fun x => ((congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ =>
        FreeFermion.polar (B.P x) (B'.P x) (R x) * Z)
        (BandFrame.field_hamiltonianOf _ hA.isGapped x)).trans
      (BandFrame.polar_comm hA.odd hA'.odd hA.herm hA'.herm hc x).symm).trans
      (congrArg (fun Z : Matrix (Fin M) (Fin M) ℂ => Z * FreeFermion.polar (B.P x) (B'.P x) (R x))
        (BandFrame.field_hamiltonianOf _ hA'.isGapped x)).symm

/-- The realizing class is unique. -/
lemma Realizes.eq {T : GradedTwistedBundle σ.twist (.trivial _)} {x y : PhasesModOdd σ}
    (h : Realizes T x)
    (k : Realizes T y) : x = y := by
  obtain ⟨N, B, A, hA, hi, rfl⟩ := h
  obtain ⟨M, B', A', hA', ki, rfl⟩ := k
  exact mk_crystallineSystem_of_iso hA hA' (hi.symm.trans ki)

/-- Every graded bundle is realized. -/
lemma exists_realizes (T : GradedTwistedBundle σ.twist (.trivial _)) : ∃ x, Realizes T x := by
  obtain ⟨N, B, A, hA, hs, hh, hi⟩ := T.exists_band
  exact ⟨_, N, B, A, ⟨hA, hh, hs⟩, hi, rfl⟩

/-- The phase realizing a graded bundle. -/
def realize (T : GradedTwistedBundle σ.twist (.trivial _)) : PhasesModOdd σ :=
  (exists_realizes T).choose

/-- Any band model computes the phase. -/
lemma realize_eq {T : GradedTwistedBundle σ.twist (.trivial _)} {N : ℕ}
    {B : BandFrame σ.twist (Fin N)}
    {A : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hA : B.IsSign A)
    (hi : T.Iso (B.graded hA.odd hA.sq)) :
    realize T = mk (BandFrame.crystallineSystem hA.isGapped) :=
  (exists_realizes T).choose_spec.eq ⟨N, B, A, hA, hi, rfl⟩

/-- The graded band of the system of a band with a Hermitian field is that graded band. -/
lemma bandGraded_crystallineSystem_iso {N : ℕ} {B : BandFrame σ.twist (Fin N)}
    {A : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hA : B.IsSign A) :
    (BandFrame.crystallineSystem hA.isGapped).bandGraded.Iso (B.graded hA.odd hA.sq) :=
  BandFrame.graded_iso_of_eq (n := Fin N) (B.bandFrame_latticeSystem)
    ((BandFrame.sign_hamiltonianOf hA.isGapped).trans hA.flatField_eq)

/-- The map sending a system to the class of its graded band. -/
def toModuleClasses : PhasesModOdd σ →+ ModuleClasses σ.twist :=
  liftHom (fun P => ModuleClasses.mk P.bandGraded)
    (fun _ _ h => GappedSystem.mk_bandGraded_of_homotopic h)
    (fun _ _ _ h => GappedSystem.mk_bandGraded_of_isDirectSum h) fun _ _ h h' =>
      ModuleClasses.mk_of_hasOddInvolution
        ((GappedSystem.iso_of_isBlochTransform h).hasOddInvolution h')

/-- The map sending a graded bundle to the phase of a system realizing it. -/
def ofModuleClasses : ModuleClasses σ.twist →+ PhasesModOdd σ :=
  ModuleClasses.liftHom realize
    (fun P Q R h => by
      obtain ⟨N, B, A, hA, hs, hh, hi⟩ := Q.exists_band
      obtain ⟨M, B', A', hA', hs', hh', hi'⟩ := R.exists_band
      have h₁ : ∀ x, fromBlocks (A x) 0 0 (A' x) * fromBlocks (A x) 0 0 (A' x) =
          (B.sum B').P x := fun x => by simp [fromBlocks_multiply, hs, hs']
      have hS : ((B.sum B').reindex finSumFinEquiv).IsSign fun x =>
          (fromBlocks (A x) 0 0 (A' x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
        ⟨(hA.sum hA').reindex _,
          fun x => ((hh x).fromBlocks (by simp) (hh' x)).submatrix _, fun x => by
          rw [submatrix_mul_equiv, h₁]
          rfl⟩
      rw [realize_eq ⟨hA, hh, hs⟩ hi, realize_eq ⟨hA', hh', hs'⟩ hi', realize_eq hS
        ((GradedTwistedBundle.iso_sum (h₁ := h₁) h hi hi').trans
          ((B.sum B').graded_iso_reindex finSumFinEquiv (hA.sum hA') h₁ (hs' := hS.sq)))]
      exact BandFrame.mk_crystallineSystem_sum rfl _ _ hS.isGapped)
    fun P h => by
      obtain ⟨N, B, A, hA, hs, hh, hi⟩ := P.exists_band
      rw [realize_eq ⟨hA, hh, hs⟩ hi]
      exact mk_of_hasOddInvolution (GappedSystem.isBlochTransform_bandGraded _)
        ((hi.trans (bandGraded_crystallineSystem_iso ⟨hA, hh, hs⟩).symm).hasOddInvolution h)

/-- The phases modulo odd involutions are the classes of graded twisted bundles, by the Bloch
transform. -/
theorem exists_addEquiv_moduleClasses :
    ∃ Φ : PhasesModOdd σ ≃+ ModuleClasses σ.twist,
      ∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
        P.IsBlochTransform T → Φ (mk P) = ModuleClasses.mk T := by
  refine ⟨toModuleClasses.toAddEquiv ofModuleClasses (hom_ext fun P => ?_)
    (ModuleClasses.hom_ext fun T => ?_), fun P T h => ?_⟩
  · show ofModuleClasses (toModuleClasses (mk P)) = mk P
    rw [toModuleClasses, liftHom_mk, ofModuleClasses, ModuleClasses.liftHom_mk,
      realize_eq (B := P.system.bandFrame) P.hamiltonian.isSign_sign
        ⟨_, TwistedBundle.IsIsoMap.refl _, fun _ _ => rfl⟩]
    refine Eq.symm ?_
    refine (GappedSystem.mk_eq_of_intertwines (P := P)
      (Q := BandFrame.crystallineSystem P.hamiltonian.isGapped_field)
      (W := P.system.bandFrame.P) ?_ (fun χ => ?_) (fun χ => ?_) fun χ => ?_).trans
      (BandFrame.mk_crystallineSystem_flatField P.hamiltonian.isGapped_field)
    · show P.system.bandFrame.Intertwines P.system.bandFrame.latticeSystem.bandFrame _
      rw [BandFrame.bandFrame_latticeSystem]
      exact P.system.bandFrame.isEvenField_P.intertwines
    · exact (congrArg (· * _) (P.system.bandFrame.herm χ).eq).trans (P.system.bandFrame.idem χ)
    · exact ((congrArg (_ * ·) (P.system.bandFrame.herm χ).eq).trans
        (P.system.bandFrame.idem χ)).trans
        (P.system.bandFrame.latticeSystem_projMatrix χ).symm
    · exact ((P.hamiltonian.isGapped_field.odd.proj_mul χ).trans
        (P.hamiltonian.isGapped_field.odd.mul_proj χ).symm).trans
        (congrArg (fun Z : Matrix (Fin P.system.rank) (Fin P.system.rank) ℂ =>
          Z * P.system.bandFrame.P χ)
          (BandFrame.field_hamiltonianOf _ P.hamiltonian.isGapped_field χ)).symm
  · show toModuleClasses (ofModuleClasses (ModuleClasses.mk T)) = ModuleClasses.mk T
    obtain ⟨N, B, A, hA, hs, hh, hi⟩ := T.exists_band
    rw [ofModuleClasses, ModuleClasses.liftHom_mk, realize_eq ⟨hA, hh, hs⟩ hi, toModuleClasses,
      liftHom_mk]
    exact ModuleClasses.mk_iso
      ((bandGraded_crystallineSystem_iso ⟨hA, hh, hs⟩).trans hi.symm)
  · show toModuleClasses (mk P) = ModuleClasses.mk T
    rw [toModuleClasses, liftHom_mk]
    exact (ModuleClasses.mk_iso (GappedSystem.iso_of_isBlochTransform h)).symm

end AltlandZirnbauer.PhasesModOdd

end
