import Canon.DerivedGeometry.DG.Perfect
import Canon.DerivedGeometry.DG.TorAmplitude.Sanity
import Canon.Lemmas.DerivedGeometry.DGModule.AmplitudeClosure
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.DGModule.FibreAmplitude
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCard
import Canon.Lemmas.DerivedGeometry.DGModule.PeriodicResolution
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Tests of perfect dg modules

The perfect modules are the smallest class that holds the shifts of the algebra and is closed under
quasi-isomorphisms, cones and retracts, and they are the compact modules.  Finite free modules are
perfect, of the amplitude of their degrees; the free module on countably many generators over the
integers is not, and neither is `ℤ/2` over `ℤ/4`.  Over `ℤ/2 × ℤ/2` the first factor is perfect,
though it has no resolution on finitely many generators.

Every semifree resolution of a perfect module has the same Tor amplitudes, and a finite complex of
free modules is perfect of the amplitude of its degrees.  So `ℤ/2` over the integers is perfect of
amplitude `[0, 1]`, with the resolution `ℤ → ℤ`, but not of amplitude `[0, 0]`.

Every perfect module has some amplitude.  Over a connective algebra the amplitude is read off the
derived tensor products with the dg modules in degree zero, and a perfect module has one with upper
end `b` exactly when it has Tor amplitude at most `b` in the sense of Lurie, *Higher algebra*,
Definition 7.2.4.21.  Over a Noetherian one perfection and amplitude are both seen at the fibres, as
in the source, and perfection is finite amplitude.  Shifts, retracts and cones have the amplitudes
that they should.
-/

namespace DerivedGeometry.PerfectSanity

open CategoryTheory DGModule

universe u v

variable {k : Type v} [CommRing k]

/-- The identity is a cycle of degree zero. -/
theorem id_mem_homCycles {A : DGAlgCat.{u} k} (M : DGModule A) :
    AddMonoidHom.id M.carrier ∈ homCycles M M 0 :=
  ⟨⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩, by
    change homD M M 0 (AddMonoidHom.id M.carrier) = 0
    ext x
    simp⟩

/-- A semifree module on finitely many generators is perfect. -/
theorem isPerfect_toDGModule {A : DGAlgCat.{u} k} (P : SemifreeModule A) [Finite P.basis] :
    IsPerfect P.toDGModule := by
  refine ⟨P, ⟨_, id_mem_homCycles _, fun n => ⟨fun y hy => ⟨y, hy, rfl⟩, fun x _ h => h⟩⟩,
    ⟨P, inferInstance, _, id_mem_homCycles _, _, id_mem_homCycles _, ?_⟩⟩
  simp

/-- The perfect modules are the smallest class of modules that holds the shifts of the algebra and
is closed under quasi-isomorphisms, cones and retracts up to homotopy. -/
theorem isPerfect_iff_thick {A : DGAlgCat.{u} k} (M : DGModule A) : M.IsPerfect ↔
    ∀ C : DGModule A → Prop,
      (∀ n : ℤ, C (SemifreeModule.free A fun _ : PUnit.{u + 1} => n).toDGModule) →
      (∀ (M N : DGModule A) (f : M ⟶ N), quasiIsomorphisms A f → (C M ↔ C N)) →
      (∀ (M N : SemifreeModule A) (f : M.toDGModule ⟶ N.toDGModule), C M.toDGModule →
        C N.toDGModule → C (SemifreeModule.cone f).toDGModule) →
      (∀ (M N : DGModule A) (i : M ⟶ N) (r : N ⟶ M), IsHomotopicTo (i ≫ r) (𝟙 _) → C N → C M) →
      C M :=
  isPerfect_iff_forall M

/-- A module with a semifree resolution `Q` is perfect if and only if `Q` is compact: a map from `Q`
to a sum of modules is homotopic to one to finitely many summands. -/
theorem isPerfect_iff_isSmall {A : DGAlgCat.{u} k} {M : DGModule A} {Q : SemifreeModule A}
    {a : Q.toDGModule ⟶ M} (ha : quasiIsomorphisms A a) : M.IsPerfect ↔ SemifreeModule.IsSmall Q :=
  (isPerfect_iff_of_resolution ha).trans
    ⟨SemifreeModule.IsRetractOfFinite.isSmall, SemifreeModule.IsSmall.isRetractOfFinite⟩

/-- A finite free module on generators of degrees in `[a, b]` is perfect of that amplitude. -/
theorem free_amplitude {R : CommDGAlgCat.{u} k} {ι : Type u} [Finite ι] (degree : ι → ℤ) {a b : ℤ}
    (h : ∀ i, a ≤ degree i ∧ degree i ≤ b) :
    IsPerfectOfTorAmplitude (SemifreeModule.free R.obj degree).toDGModule a b := by
  have : Finite (SemifreeModule.free R.obj degree).basis := ‹_›
  refine ⟨SemifreeModule.free R.obj degree, ⟨_, id_mem_homCycles _, fun n =>
    ⟨fun y hy => ⟨y, hy, rfl⟩, fun x _ h => h⟩⟩,
    ⟨_, this, _, id_mem_homCycles _, _, id_mem_homCycles _, ?_⟩, TorAmplitudeSanity.free degree h⟩
  simp

/-- Perfect of some amplitude is perfect. -/
theorem isPerfect_of_amplitude {R : CommDGAlgCat.{u} k} {M : DGModule R.obj} {a b : ℤ}
    (h : IsPerfectOfTorAmplitude M a b) : IsPerfect M :=
  let ⟨Q, hQ, hf, _⟩ := h
  ⟨Q, hQ, hf⟩

/-- A map of degree zero is linear. -/
theorem map_smul_of_degree_zero {A : DGAlgCat.{u} k} {M N : DGModule A}
    {f : M.carrier →+ N.carrier} (hf : f ∈ homCycles M N 0) (a : A.carrier) (x : M.carrier) :
    f (a • x) = a • f x := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | @homogeneous n a => rw [hf.1.2 a.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

/-- A map of degree zero sends a combination of generators to the combination of their images. -/
theorem map_mem_span {A : DGAlgCat.{u} k} {P : SemifreeModule A} {ι : Type u}
    {N : DGModule A} (F : P.toDGModule.carrier →+ N.carrier)
    (hF : ∀ (a : A.carrier) x, F (a • x) = a • F x) (g : N.carrier →+ (ι →₀ A.carrier))
    (hg : ∀ (a : A.carrier) x, g (a • x) = a • g x) (s : Set ι)
    (hs : ∀ i, ↑(g (F (Finsupp.single i 1))).support ⊆ s) (x : P.basis →₀ A.carrier) :
    ↑(g (F x)).support ⊆ s := by
  classical
  induction x using Finsupp.induction_linear with
  | zero =>
    have : g (F (0 : P.toDGModule.carrier)) = 0 := by rw [map_zero, map_zero]
    exact (congrArg Finsupp.support this).trans Finsupp.support_zero ▸ by simp
  | add x y hx hy =>
    have : g (F ((x + y : P.basis →₀ A.carrier) : P.toDGModule.carrier)) = g (F x) + g (F y) := by
      rw [← map_add g]
      exact congrArg g (map_add F x y)
    rw [this]
    exact (Finset.coe_subset.mpr Finsupp.support_add).trans (by
      rw [Finset.coe_union]
      exact Set.union_subset hx hy)
  | single i c =>
    have : g (F (Finsupp.single i c : P.basis →₀ A.carrier)) =
        c • g (F (Finsupp.single i 1 : P.basis →₀ A.carrier)) := by
      rw [← hg]
      refine congrArg g (Eq.trans (congrArg F ?_) (hF c _))
      show Finsupp.single i c = c • Finsupp.single i (1 : A.carrier)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact (Finset.coe_subset.mpr Finsupp.support_smul).trans (hs i)

/-- Over a nonzero algebra with nothing in degree one, a free module on infinitely many generators
of degree zero is not perfect. -/
theorem not_isPerfect_free_infinite {A : DGAlgCat.{u} k} (ι : Type u) [Infinite ι]
    (h₁ : A.deg 1 = ⊥) (hne : (1 : A.carrier) ≠ 0) :
    ¬ IsPerfect (SemifreeModule.free A (fun _ : ι => (0 : ℤ))).toDGModule := by
  let M := SemifreeModule.free A (fun _ : ι => (0 : ℤ))
  rintro ⟨Q, ⟨f, hf, hfi⟩, P, hP, i, hi, r, hr, hri⟩
  classical
  have := Fintype.ofFinite P.basis
  let s : Finset ι := Finset.univ.biUnion fun b : P.basis =>
    ((f (r (Finsupp.single b 1 : P.basis →₀ A.carrier)) : ι →₀ A.carrier)).support
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
  have hd1 : A.d 1 = 0 := by
    have := A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
    simpa using this
  let y : ι →₀ A.carrier := Finsupp.single j 1
  have hy : y ∈ M.toDGModule.cycles 0 := by
    refine ⟨M.single_mem (SetLike.one_mem_graded A.deg) (by simp [M]), ?_⟩
    show SemifreeModule.extendD A (ι := ι) (fun _ => 0) (Finsupp.single j 1) = 0
    rw [SemifreeModule.extendD_single, hd1, Finsupp.single_zero, smul_zero, add_zero]
  have hb : ∀ z ∈ M.toDGModule.boundaries 0, (z : ι →₀ A.carrier) = 0 := by
    rintro _ ⟨(z : ι →₀ A.carrier), hz, rfl⟩
    have hz0 : z = 0 := Finsupp.ext fun l => by
      have hl : z l ∈ A.deg (0 + 1 - 0) := hz l
      rw [show (0 + 1 - 0 : ℤ) = 1 by norm_num, h₁] at hl
      exact (Submodule.mem_bot _).mp hl
    subst hz0
    exact map_zero _
  obtain ⟨x, hx, hxq⟩ := (hfi 0).1 y hy
  have hxy : f x - (show M.toDGModule.carrier from y) ∈ M.toDGModule.boundaries 0 :=
    (QuotientAddGroup.eq_iff_sub_mem).mp hxq
  have hxy' : (f x : ι →₀ A.carrier) = y := sub_eq_zero.mp (hb _ hxy)
  obtain ⟨h, hh, hh'⟩ := hri
  have hfd : ∀ w, f (Q.toDGModule.d w) = M.toDGModule.d (f w) := fun w => by
    have := DFunLike.congr_fun (show homD _ _ 0 f = 0 from hf.2) w
    simp at this
    exact (sub_eq_zero.mp this).symm
  have hxr : (f (r (i x)) : ι →₀ A.carrier) = f x := by
    have hx' := DFunLike.congr_fun hh' x
    simp only [homD_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, (show Q.toDGModule.d x = 0 from hx.2), map_zero, smul_zero,
      sub_zero] at hx'
    have e : f (x - r (i x)) = M.toDGModule.d (f (h x)) := by rw [← hx', hfd]
    have hm : f (x - r (i x)) ∈ M.toDGModule.boundaries 0 :=
      ⟨f (h x), by simpa using hf.1.1 (hh.1 hx.1), e.symm⟩
    have := hb _ hm
    rw [map_sub] at this
    exact (sub_eq_zero.mp this).symm
  have hsub := map_mem_span (A := A) (P := P) r (map_smul_of_degree_zero hr)
    (show Q.toDGModule.carrier →+ (ι →₀ A.carrier) from f) (map_smul_of_degree_zero hf) s
    (fun b => Finset.coe_subset.mpr fun l hl => Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hl⟩)
    (i x : P.basis →₀ A.carrier)
  have h1 : (1 : A.carrier) = 0 := by
    by_contra hne
    refine hj (Finset.mem_coe.mp (hsub ?_))
    show j ∈ Finsupp.support (α := ι) (M := A.carrier) (f (r (i x)))
    rw [show (f (r (i x)) : ι →₀ A.carrier) = Finsupp.single j 1 from hxr.trans hxy']
    exact Finsupp.mem_support_iff.mpr (by rwa [Finsupp.single_eq_same])
  exact hne h1

/-- The free module on countably many generators of degree zero over the integers is not
perfect. -/
theorem not_isPerfect_countable :
    ¬ IsPerfect (SemifreeModule.free (PolynomialForm.dgAlgebra.{0} ℤ 0).obj
      (fun _ : ℕ => (0 : ℤ))).toDGModule :=
  not_isPerfect_free_infinite ℕ (TorAmplitudeSanity.deg_forms_point ℤ one_ne_zero) fun h1 => by
    have h2 := congrArg (ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 0) ℤ)
      (M := Fin 0 → MvPolynomial (Fin 0) ℤ))
      (show (1 : PolynomialForm ℤ 0) = 0 from h1)
    simp at h2

/-- Nor is it perfect of amplitude `[0, 0]`, though it is flat. -/
theorem not_amplitude_countable :
    ¬ IsPerfectOfTorAmplitude (SemifreeModule.free (PolynomialForm.dgAlgebra.{0} ℤ 0).obj
      (fun _ : ℕ => (0 : ℤ))).toDGModule 0 0 :=
  fun h => not_isPerfect_countable (isPerfect_of_amplitude h)

/-- The unit of the integers is not perfect of amplitude `[1, 1]`: every resolution of it has
homology in degree zero. -/
theorem unit_not_amplitude_one :
    ¬ IsPerfectOfTorAmplitude
      (SemifreeModule.unit (PolynomialForm.dgAlgebra.{0} ℤ 0).obj).toDGModule 1 1 := by
  let A := PolynomialForm.dgAlgebra.{0} ℤ 0
  rintro ⟨Q, ⟨f, hf, hfi⟩, -, hT⟩
  have hd1 : A.obj.d 1 = 0 := by
    have := A.obj.d_mul (1 : A.obj.carrier) (SetLike.one_mem_graded A.obj.deg)
    simpa using this
  let M := SemifreeModule.unit A.obj
  let y : PUnit.{1} →₀ A.obj.carrier := Finsupp.single PUnit.unit 1
  have hy : y ∈ M.toDGModule.cycles 0 := by
    refine ⟨M.single_mem (SetLike.one_mem_graded A.obj.deg) (by simp [M]), ?_⟩
    show SemifreeModule.extendD A.obj (ι := PUnit.{1}) (fun _ => 0)
      (Finsupp.single PUnit.unit 1) = 0
    rw [SemifreeModule.extendD_single, hd1, Finsupp.single_zero, smul_zero, add_zero]
  obtain ⟨x, hx, hxq⟩ := (hfi 0).1 y hy
  have hxy : f x - (show M.toDGModule.carrier from y) ∈ M.toDGModule.boundaries 0 :=
    (QuotientAddGroup.eq_iff_sub_mem).mp hxq
  have hV := hT A (𝟙 A) (fun n hn => TorAmplitudeSanity.deg_forms_point ℤ hn) 0 (by simp)
  have hd : (fun i => (Q.differential i).mapRange (𝟙 A : A ⟶ A).hom.toAlgHom (map_zero _)) =
      Q.differential := funext fun i => Finsupp.ext fun j => rfl
  have hxb : x ∈ Q.toDGModule.boundaries 0 := by
    have hx' : x ∈ (Q.baseChange (𝟙 A : A ⟶ A).hom).toDGModule.cycles 0 := ⟨hx.1, by
      show SemifreeModule.extendD A.obj
        (fun i => (Q.differential i).mapRange (𝟙 A : A ⟶ A).hom.toAlgHom (map_zero _)) x = 0
      rw [hd]
      exact hx.2⟩
    obtain ⟨w, hw, hwx⟩ := hV hx'
    refine ⟨w, hw, ?_⟩
    rw [← hwx]
    show _ = SemifreeModule.extendD A.obj
      (fun i => (Q.differential i).mapRange (𝟙 A : A ⟶ A).hom.toAlgHom (map_zero _)) w
    rw [hd]
    rfl
  have hb : ∀ z ∈ M.toDGModule.boundaries 0, (z : PUnit.{1} →₀ A.obj.carrier) = 0 := by
    rintro _ ⟨(z : PUnit.{1} →₀ A.obj.carrier), hz, rfl⟩
    have hz0 : z = 0 := Finsupp.ext fun l => by
      have hl : z l ∈ A.obj.deg (0 + 1 - 0) := hz l
      rw [TorAmplitudeSanity.deg_forms_point ℤ (by simp)] at hl
      exact (Submodule.mem_bot _).mp hl
    subst hz0
    exact map_zero _
  have hfx : f x ∈ M.toDGModule.boundaries 0 := by
    obtain ⟨w, hw, rfl⟩ := hxb
    refine ⟨f w, by simpa using hf.1.1 hw, ?_⟩
    have := DFunLike.congr_fun (show homD _ _ 0 f = 0 from hf.2) w
    simp at this
    exact sub_eq_zero.mp this
  have hy0 : y = 0 := hb y (sub_sub_cancel (f x) (show M.toDGModule.carrier from y) ▸
    sub_mem hfx hxy)
  have h1 : (1 : PolynomialForm ℤ 0) = 0 := by
    have := DFunLike.congr_fun hy0 PUnit.unit
    rw [Finsupp.single_eq_same] at this
    exact this
  have h2 := congrArg (ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 0) ℤ)
    (M := Fin 0 → MvPolynomial (Fin 0) ℤ)) h1
  simp at h2

/-- A map onto the zero module is no resolution unless the source is acyclic: the unit of the
integers is not. -/
theorem not_inducesIso_zero :
    ¬ InducesIsoOnHomology
      (M := (SemifreeModule.unit (PolynomialForm.dgAlgebra.{0} ℤ 0).obj).toDGModule)
      (N := (SemifreeModule.free (PolynomialForm.dgAlgebra.{0} ℤ 0).obj
        (ι := PEmpty.{1}) PEmpty.elim).toDGModule) 0 := by
  let A := PolynomialForm.dgAlgebra.{0} ℤ 0
  intro h
  have hd1 : A.obj.d 1 = 0 := by
    have := A.obj.d_mul (1 : A.obj.carrier) (SetLike.one_mem_graded A.obj.deg)
    simpa using this
  let M := SemifreeModule.unit A.obj
  let y : PUnit.{1} →₀ A.obj.carrier := Finsupp.single PUnit.unit 1
  have hy : y ∈ M.toDGModule.cycles 0 := by
    refine ⟨M.single_mem (SetLike.one_mem_graded A.obj.deg) (by simp [M]), ?_⟩
    show SemifreeModule.extendD A.obj (ι := PUnit.{1}) (fun _ => 0)
      (Finsupp.single PUnit.unit 1) = 0
    rw [SemifreeModule.extendD_single, hd1, Finsupp.single_zero, smul_zero, add_zero]
  obtain ⟨(w : PUnit.{1} →₀ A.obj.carrier), hw, hwy⟩ := (h 0).2 y hy (zero_mem _)
  have hw0 : w = 0 := Finsupp.ext fun l => by
    have hl : w l ∈ A.obj.deg (0 + 1 - 0) := hw l
    rw [TorAmplitudeSanity.deg_forms_point ℤ (by simp)] at hl
    exact (Submodule.mem_bot _).mp hl
  subst hw0
  have h0 : (0 : PUnit.{1} →₀ A.obj.carrier) = y := (map_zero _).symm.trans hwy
  have h1 : (0 : PolynomialForm ℤ 0) = 1 := by
    have := DFunLike.congr_fun h0 PUnit.unit
    rw [Finsupp.single_eq_same] at this
    exact this
  have h2 := congrArg (ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 0) ℤ)
    (M := Fin 0 → MvPolynomial (Fin 0) ℤ)) h1
  simp at h2

/-- The algebra is perfect over itself. -/
theorem isPerfect_self {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) : (self A).IsPerfect := by
  let F := SemifreeModule.free A fun _ : PUnit.{u + 1} => 0
  have : Finite F.basis := inferInstanceAs (Finite PUnit)
  have h1 : A.d 1 = 0 := by simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  let f : F.toDGModule ⟶ self A := F.lift (fun _ => (1 : A.carrier))
    (fun _ => SetLike.one_mem_graded A.deg) fun _ => h1.trans (map_zero _).symm
  have hf (x : PUnit →₀ A.carrier) : f.toLinearMap x = x ⟨⟩ :=
    (Finsupp.linearCombination_unique (α := PUnit.{u + 1}) (R := A.carrier) x
      fun _ => (1 : A.carrier)).trans (mul_one _)
  refine (isPerfect_iff_of_quasiIso (f := f) (quasiIsomorphisms_of_bijective
    ⟨fun (x y : PUnit →₀ A.carrier) h => ?_, fun a => ⟨Finsupp.single ⟨⟩ a, ?_⟩⟩
      fun n a ha => ⟨Finsupp.single ⟨⟩ a, F.single_mem ha (add_zero n), ?_⟩)).1 ?_
  · exact Finsupp.ext fun _ => (hf x).symm.trans (h.trans (hf y))
  · exact (hf _).trans Finsupp.single_eq_same
  · exact (hf _).trans Finsupp.single_eq_same
  · exact isPerfect_toDGModule F

/-- The algebra `ℤ/2 × ℤ/2`. -/
noncomputable def product : CommDGAlgCat.{0} ℤ :=
  .ofAlgebra ℤ (ZMod 2 × ZMod 2)

/-- The first factor of `ℤ/2 × ℤ/2`, as a module over the product. -/
noncomputable def factor : DGModule product.obj :=
  .restrictScalars (show product.obj ⟶ _ from degreeZeroHom (AlgHom.fst ℤ (ZMod 2) (ZMod 2)))
    (.self _)

/-- The first factor of `ℤ/2 × ℤ/2` is a retract of the product, hence perfect. -/
theorem isPerfect_factor : factor.IsPerfect := by
  have hmem {V W : Type} [CommRing V] [CommRing W] (f : V →+ W) {n : ℤ} {x : V}
      (hx : x ∈ CommDGAlgCat.degreeZeroDeg ℤ V n) :
      f x ∈ CommDGAlgCat.degreeZeroDeg ℤ W n := by
    by_cases hn : n = 0
    · exact hn ▸ CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
      exact zero_mem _
  let i : factor ⟶ self product.obj :=
    { toLinearMap :=
        { toFun (x : ZMod 2) := (x, (0 : ZMod 2))
          map_add' _ _ := Prod.ext rfl (add_zero 0).symm
          map_smul' a _ := Prod.ext rfl (mul_zero a.2).symm }
      map_mem := fun {n x} hx => hmem (AddMonoidHom.inl (ZMod 2) (ZMod 2)) hx
      map_d := fun x => rfl }
  let r : self product.obj ⟶ factor :=
    { toLinearMap :=
        { toFun (x : ZMod 2 × ZMod 2) := x.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_mem := fun {n x} hx => hmem (AddMonoidHom.fst (ZMod 2) (ZMod 2)) hx
      map_d := fun x => rfl }
  exact (isPerfect_self product.obj).of_retract (i := i) (r := r) (.refl _)

/-- An algebra in degree zero has nothing in other degrees. -/
theorem deg_ofAlgebra {A : Type} [CommRing A] {n : ℤ} (hn : n ≠ 0) :
    (CommDGAlgCat.ofAlgebra ℤ A).obj.deg n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn

/-- The factor has no semifree resolution on finitely many generators: a finite free module over the
product has `4 ^ n` elements, a finite complex with homology `ℤ/2` has `2 * m ^ 2`. -/
theorem infinite_of_resolution_factor {Q : SemifreeModule product.obj}
    (hQ : IsSemifreeResolution Q factor) : Infinite Q.basis := by
  have : Finite product.obj.carrier := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
  obtain ⟨f, hf, h⟩ := hQ
  refine infinite_basis_of_card (M := factor) ?_ (fun n hn => ?_) ?_ hf (fun y hy => ?_)
    fun n => (h n).2
  · exact ⟨2, (Nat.card_prod ..).trans (by rw [Nat.card_zmod])⟩
  · exact (AddSubgroup.eq_bot_iff_forall _).2 fun _ =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := ℤ) (A := ZMod 2) hn
  · rw [show Nat.card factor.carrier = 2 from Nat.card_zmod 2]
    exact Nat.prime_two.prime.irreducible.not_isSquare
  · exact let ⟨x, hx, e⟩ := (h 0).1 y hy
      ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.1 e⟩

/-- The map of algebras from `ℤ/4` to `ℤ/2`. -/
noncomputable def toModTwo : (CommDGAlgCat.ofAlgebra ℤ (ZMod 4)).obj ⟶
    (CommDGAlgCat.ofAlgebra ℤ (ZMod 2)).obj :=
  degreeZeroHom (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toIntAlgHom

/-- The module `ℤ/2` over `ℤ/4` is not perfect, though it is finite. -/
theorem not_isPerfect_modTwo : ¬ ((self _).restrictScalars toModTwo).IsPerfect := by
  have : Nontrivial (CommDGAlgCat.ofAlgebra ℤ (ZMod 2)).obj.carrier :=
    inferInstanceAs (Nontrivial (ZMod 2))
  refine PeriodicResolution.not_isPerfect (t := (2 : ZMod 4)) (fun _ => deg_ofAlgebra)
    (fun _ => deg_ofAlgebra) (ZMod.ringHom_surjective _) ?_ ?_
  · change ∀ a : ZMod 4, (a.cast : ZMod 2) = 0 ↔ ∃ b, b * 2 = a
    decide
  · change ∀ a : ZMod 4, a * 2 = 0 ↔ (a.cast : ZMod 2) = 0
    decide

/-- The resolution does not matter: a module is perfect of amplitude `[a, b]` if and only if it is
perfect and any one of its semifree resolutions has that amplitude. -/
theorem amplitude_iff_of_resolution {R : CommDGAlgCat.{u} k} {M : DGModule R.obj}
    {Q : SemifreeModule R.obj} (hQ : IsSemifreeResolution Q M) (a b : ℤ) :
    M.IsPerfectOfTorAmplitude a b ↔ M.IsPerfect ∧ Q.HasTorAmplitude a b :=
  let ⟨_, hp⟩ := isSemifreeResolution_iff.1 hQ
  isPerfectOfTorAmplitude_iff_of_resolution hp

/-- A finite complex of free modules with generators in degrees from `a` to `b` is perfect of that
amplitude, whatever its differential. -/
theorem amplitude_of_degree {R : CommDGAlgCat.{u} k} (P : SemifreeModule R.obj) [Finite P.basis]
    {a b : ℤ} (h : ∀ i, a ≤ P.degree i ∧ P.degree i ≤ b) :
    P.toDGModule.IsPerfectOfTorAmplitude a b :=
  isPerfectOfTorAmplitude_toDGModule.2 (TorAmplitudeSanity.of_degree h)

/-- Every perfect module has some Tor amplitude. -/
theorem exists_amplitude {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M : DGModule R.obj} :
    M.IsPerfect ↔ ∃ a b, M.IsPerfectOfTorAmplitude a b :=
  ⟨IsPerfect.exists_isPerfectOfTorAmplitude, fun ⟨_, _, h⟩ => isPerfect_of_amplitude h⟩

/-- Over a connective algebra a module is perfect of amplitude `[a, b]` if and only if it is perfect
and its derived tensor product with every dg module in degree zero, taken with any semifree
resolution, has homology in degrees from `a` to `b` only. -/
theorem amplitude_iff_discrete_modules {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0) {M : DGModule R.obj}
    {Q : SemifreeModule R.obj} (hQ : IsSemifreeResolution Q M) (a b : ℤ) :
    M.IsPerfectOfTorAmplitude a b ↔ M.IsPerfect ∧ ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) →
      ∀ n ∉ Set.Icc a b, (N.tensorSemifree Q).HomologyVanishes n :=
  (amplitude_iff_of_resolution hQ a b).trans
    (and_congr_right' (TorAmplitudeSanity.iff_discrete_modules hR Q a b))

/-- Over a connective algebra a perfect module has Tor amplitude at most `b` in the one-sided sense,
its derived tensor products with dg modules in degree zero having no homology above `b`, if and only
if it is perfect of some amplitude that ends at `b`. -/
theorem exists_amplitude_iff_upper_bound {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0) {M : DGModule R.obj}
    {Q : SemifreeModule R.obj} (hQ : IsSemifreeResolution Q M) (b : ℤ) :
    (∃ a, M.IsPerfectOfTorAmplitude a b) ↔ M.IsPerfect ∧
      ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) → ∀ n, b < n →
        (N.tensorSemifree Q).HomologyVanishes n :=
  exists_isPerfectOfTorAmplitude_iff hR hQ

section Fibres

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [IsNoetherianRing R.zeroHomology]
  (hR : ∀ n < 0, R.obj.deg n = ⊥) (hfin : ∀ n, (self R.obj).HasFiniteHomology n)
  {M : DGModule R.obj} (hM : ∀ n, M.HasFiniteHomology n) {Q : SemifreeModule R.obj}
  (hQ : IsSemifreeResolution Q M)

include hR hfin hM hQ

/-- Over a Noetherian connective algebra a module with finitely generated homology, bounded below,
is perfect of amplitude `[a, b]` if and only if its derived tensor products with fields have
homology in degrees from `a` to `b` only. -/
theorem amplitude_iff_fibres {c : ℤ} (hc : ∀ n < c, M.HomologyVanishes n) (a b : ℤ) :
    M.IsPerfectOfTorAmplitude a b ↔
      ∀ (K : Type u) [Field K] [Algebra k K] (φ : R ⟶ CommDGAlgCat.ofAlgebra k K),
        ∀ n ∉ Set.Icc a b, (Q.baseChange φ.hom).toDGModule.HomologyVanishes n :=
  let ⟨_, hp⟩ := isSemifreeResolution_iff.1 hQ
  isPerfectOfTorAmplitude_iff_field hR hfin hc hM hp

/-- The criterion of the source: if such a module has no homology in negative degrees, as a
cotangent complex, it is perfect of amplitude `[0, 1]` if and only if its fibres have no homology
above degree one. -/
theorem amplitude_zero_one_iff_fibres (h0 : ∀ n < 0, M.HomologyVanishes n) :
    M.IsPerfectOfTorAmplitude 0 1 ↔
      ∀ (K : Type u) [Field K] [Algebra k K] (φ : R ⟶ CommDGAlgCat.ofAlgebra k K),
        ∀ n > 1, (Q.baseChange φ.hom).toDGModule.HomologyVanishes n :=
  let ⟨_, hp⟩ := isSemifreeResolution_iff.1 hQ
  isPerfectOfTorAmplitude_iff_field_above hR hfin h0 hM hp

/-- Such a module, bounded below, is perfect if and only if it has finite Tor amplitude: its derived
tensor products with the dg modules in degree zero have no homology above some degree. -/
theorem isPerfect_iff_finite_amplitude {c : ℤ} (hc : ∀ n < c, M.HomologyVanishes n) :
    M.IsPerfect ↔ ∃ b : ℤ, ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) → ∀ n > b,
      (N.tensorSemifree Q).HomologyVanishes n :=
  let ⟨_, hp⟩ := isSemifreeResolution_iff.1 hQ
  isPerfect_iff_exists_above hR hfin hc hM hp

end Fibres

/-- Shifts, retracts up to homotopy and cones: the shift by `n` moves both bounds by `n`, a retract
keeps them, and so does the cone of a map whose source has them one degree lower. -/
theorem amplitude_closure {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (a b : ℤ) :
    (∀ (Q : SemifreeModule R.obj) (n : ℤ), Q.toDGModule.IsPerfectOfTorAmplitude a b →
        (Q.shift n).toDGModule.IsPerfectOfTorAmplitude (a + n) (b + n)) ∧
      (∀ (M N : DGModule R.obj) (i : M ⟶ N) (r : N ⟶ M), IsHomotopicTo (i ≫ r) (𝟙 M) →
        N.IsPerfectOfTorAmplitude a b → M.IsPerfectOfTorAmplitude a b) ∧
      ∀ (P Q : SemifreeModule R.obj) (f : P.toDGModule ⟶ Q.toDGModule),
        P.toDGModule.IsPerfectOfTorAmplitude (a - 1) (b - 1) →
        Q.toDGModule.IsPerfectOfTorAmplitude a b →
        (SemifreeModule.cone f).toDGModule.IsPerfectOfTorAmplitude a b :=
  ⟨fun _ n h => h.shift n, fun _ _ _ _ h hN => hN.of_retract h, fun _ _ f hP hQ => hP.cone hQ f⟩

open TorAmplitudeSanity

/-- The differential of the complex `ℤ → ℤ` of multiplication by two. -/
theorem timesTwo_d (x : Bool →₀ ℤ) :
    timesTwo.toDGModule.d x = (Finsupp.single false (2 * x true) : Bool →₀ ℤ) := by
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero timesTwo.toDGModule.d).trans (by simp; rfl)
  | add x y hx hy =>
    refine (map_add timesTwo.toDGModule.d x y).trans ((congrArg₂ (· + ·) hx hy).trans ?_)
    exact (Finsupp.single_add ..).symm.trans (by rw [Finsupp.add_apply, mul_add])
  | single i c =>
    have hc : Twist.twist (CommDGAlgCat.ofAlgebra ℤ ℤ).obj c = c :=
      (Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero c)).trans (by simp)
    refine (SemifreeModule.extendD_single twoDifferential i c).trans ?_
    rw [hc]
    cases i
    · simp [twoDifferential]
    · simp [twoDifferential, mul_comm]

/-- The elements of the complex `ℤ → ℤ` of degree `n`. -/
theorem timesTwo_deg {n : ℤ} {x : Bool →₀ ℤ} (hx : x ∈ timesTwo.toDGModule.deg n) :
    (n ≠ 0 → x false = 0) ∧ (n ≠ 1 → x true = 0) :=
  ⟨fun hn => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (by simpa [twoDegree] using hn)
    (show x false ∈ CommDGAlgCat.degreeZeroDeg ℤ ℤ (n - twoDegree false) from hx false),
  fun hn => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (by simpa [twoDegree, sub_eq_zero] using hn)
    (show x true ∈ CommDGAlgCat.degreeZeroDeg ℤ ℤ (n - twoDegree true) from hx true)⟩

/-- The complex `ℤ → ℤ` of multiplication by two resolves `ℤ/2`. -/
theorem isSemifreeResolution_timesTwo :
    IsSemifreeResolution timesTwo ((self _).restrictScalars modTwo.hom) := by
  let f : (Bool →₀ ℤ) →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (Finsupp.applyAddHom false)
  have hf (x : Bool →₀ ℤ) : f x = (x false : ZMod 2) := rfl
  refine ⟨f, ⟨⟨fun {n} (x : Bool →₀ ℤ) hx => ?_, fun {n} (a : ℤ) ha (x : Bool →₀ ℤ) => ?_⟩, ?_⟩,
    fun n => ⟨fun (y : ZMod 2) hy => ?_, fun (x : Bool →₀ ℤ) hx hb => ?_⟩⟩
  · rw [add_zero]
    change (x false : ZMod 2) ∈ CommDGAlgCat.degreeZeroDeg ℤ (ZMod 2) n
    by_cases hn : n = 0
    · exact hn ▸ CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [(timesTwo_deg hx).1 hn, Int.cast_zero]
      exact zero_mem _
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact Int.cast_mul (α := ZMod 2) a (x false)
  · refine AddMonoidHom.ext fun (x : Bool →₀ ℤ) => ?_
    have e : f (timesTwo.toDGModule.d x) = 0 := by
      rw [timesTwo_d]
      exact (congrArg (Int.cast (R := ZMod 2)) Finsupp.single_eq_same).trans
        ((Int.cast_mul ..).trans (zero_mul _))
    refine (homD_apply ..).trans ?_
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    exact (zero_sub (f (timesTwo.toDGModule.d x))).trans (neg_eq_zero.2 e)
  · by_cases hn : n = 0
    · subst hn
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨(Finsupp.single false m : Bool →₀ ℤ), ⟨timesTwo.single_mem
        (CommDGAlgCat.mem_degreeZeroDeg_zero m) rfl, (timesTwo_d _).trans (by simp; rfl)⟩,
          congrArg _ (congrArg (Int.cast (R := ZMod 2)) Finsupp.single_eq_same)⟩
    · obtain rfl : y = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := ℤ) hn hy.1
      exact ⟨0, zero_mem _, congrArg _ (map_zero f)⟩
  · have hd : (Finsupp.single false (2 * x true) : Bool →₀ ℤ) = 0 := (timesTwo_d x).symm.trans hx.2
    have ht : x true = 0 := by simpa using hd
    obtain ⟨z, -, e⟩ := hb
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x false) 2).1 (show f x = 0 from e.symm)
    refine ⟨(Finsupp.single true c : Bool →₀ ℤ), timesTwo.single_mem (m := n) ?_ rfl,
      (timesTwo_d _).trans (Finsupp.ext fun i => ?_ : _ = x)⟩
    · by_cases hn : n = 0
      · exact hn ▸ CommDGAlgCat.mem_degreeZeroDeg_zero c
      · obtain rfl : c = 0 := by simpa [(timesTwo_deg hx.1).1 hn] using hc
        exact zero_mem _
    · cases i
      · simp [hc]
      · simp [ht]

/-- The module `ℤ/2` over the integers is perfect of amplitude `[0, 1]`, but not of amplitude
`[0, 0]`, though it sits in degree zero. -/
theorem amplitude_modTwo :
    ((self _).restrictScalars modTwo.hom).IsPerfectOfTorAmplitude 0 1 ∧
      ¬ ((self _).restrictScalars modTwo.hom).IsPerfectOfTorAmplitude 0 0 := by
  have : Finite timesTwo.basis := inferInstanceAs (Finite Bool)
  obtain ⟨_, hp⟩ := isSemifreeResolution_iff.1 isSemifreeResolution_timesTwo
  have h (a b : ℤ) := isPerfectOfTorAmplitude_iff_of_resolution (a := a) (b := b) hp
  exact ⟨(h 0 1).2 ⟨(isPerfect_iff_of_resolution hp).2 timesTwo.isRetractOfFinite,
    timesTwo_hasTorAmplitude⟩, fun h' => timesTwo_not_hasTorAmplitude ((h 0 0).1 h').2⟩

/-- Tor amplitude is not the range of the homology: a module that sits in degree zero can be perfect
of amplitude `[0, 1]` without having amplitude `[0, 0]`. -/
theorem exists_amplitude_zero_one :
    ∃ M : DGModule (CommDGAlgCat.ofAlgebra ℤ ℤ).obj, (∀ n ≠ 0, M.deg n = ⊥) ∧
      M.IsPerfectOfTorAmplitude 0 1 ∧ ¬ M.IsPerfectOfTorAmplitude 0 0 :=
  ⟨_, fun _ hn => (AddSubgroup.eq_bot_iff_forall _).2 fun _ =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := ℤ) (A := ZMod 2) hn, amplitude_modTwo⟩

end DerivedGeometry.PerfectSanity
