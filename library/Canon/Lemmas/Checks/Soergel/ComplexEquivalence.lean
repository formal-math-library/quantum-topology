import Canon.Lemmas.Checks.Soergel.GradedBimodules
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.DirectSumPieces

/-!
# Complexes of graded bimodules as bigraded bimodules

A complex of graded bimodules over a polynomial ring is a cochain complex in the category of graded
bimodules.  The library stores it as the direct sum of its terms, with two gradings and a
differential.  The two categories are equivalent
(`Checks.SoergelComplexes.complexEquivalence`): every complex of the library comes from a cochain
complex, unique up to isomorphism (`Checks.SoergelComplexes.exists_total_iso_iff`).
-/

open CategoryTheory MulOpposite Soergel

noncomputable section

namespace Checks.SoergelComplexes

variable {k : Type} [CommRing k] {n : ℕ}

open GradedBimodule

/-- The parts of a direct sum of graded modules, indexed by the degree and the summand, decompose
it. -/
theorem isInternal_map_lof (V : ℤ → GradedBimodule k n) :
    DirectSum.IsInternal fun p : ℤ × ℤ =>
      ((V p.2).piece p.1).map (DirectSum.lof k ℤ (fun b => (V b).carrier) p.2) := by
  refine Internal.isInternal_of_proj _ (eq_top_iff.mpr fun x _ => ?_)
    (fun p => DirectSum.lof k ℤ (fun b => (V b).carrier) p.2 ∘ₗ
      Internal.proj (V p.2).piece (V p.2).isInternal p.1 ∘ₗ
        DirectSum.component k ℤ (fun b => (V b).carrier) p.2) ?_ ?_
  · induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of b v =>
      refine Internal.induction_of_isInternal (V b).piece (V b).isInternal
        (motive := fun v => DirectSum.of (fun b => (V b).carrier) b v ∈ _) ?_ (fun a v hv => ?_)
        (fun v w hv hw => ?_) v
      · rw [map_zero]
        exact zero_mem _
      · exact Submodule.mem_iSup_of_mem (a, b) ⟨v, hv, rfl⟩
      · rw [map_add]
        exact add_mem hv hw
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
  · rintro ⟨a, b⟩ _ ⟨v, hv, rfl⟩
    simp only [LinearMap.comp_apply]
    rw [DirectSum.component.lof_self, Internal.proj_of_mem _ _ hv]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hne _ ⟨v, hv, rfl⟩
    simp only [LinearMap.comp_apply]
    rw [DirectSum.component.of]
    split_ifs with h
    · subst h
      rw [Internal.proj_of_mem_ne _ _ (fun h => hne (by rw [h])) hv, map_zero]
    · rw [map_zero, map_zero]

/-- The differential of the direct sum of the terms of a complex. -/
def totalD (C : CochainComplex (GradedBimodule k n) ℤ) :
    (DirectSum ℤ fun b => (C.X b).carrier) →ₗ[k] DirectSum ℤ fun b => (C.X b).carrier :=
  DirectSum.toModule k ℤ _ fun b =>
    DirectSum.lof k ℤ (fun b => (C.X b).carrier) (b + 1) ∘ₗ linear (C.d b (b + 1))

/-- The differential on an element of one of the terms. -/
theorem totalD_lof (C : CochainComplex (GradedBimodule k n) ℤ) (b : ℤ) (m : (C.X b).carrier) :
    totalD C (DirectSum.lof k ℤ (fun b => (C.X b).carrier) b m) =
      DirectSum.lof k ℤ (fun b => (C.X b).carrier) (b + 1) (linear (C.d b (b + 1)) m) := by
  rw [totalD, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- A complex of graded bimodules as one bigraded bimodule with a differential: the direct sum of
its terms. -/
def total (C : CochainComplex (GradedBimodule k n) ℤ) : BimoduleComplex k n where
  carrier := DirectSum ℤ fun b => (C.X b).carrier
  xl i := DirectSum.lmap fun b => (C.X b).mulLeft i
  xr i := DirectSum.lmap fun b => (C.X b).mulRight i
  xl_comm i j := by
    ext b m : 2
    simpa using congrArg _ (LinearMap.congr_fun ((C.X b).mulLeft_comm i j) m)
  xr_comm i j := by
    ext b m : 2
    simpa using congrArg _ (LinearMap.congr_fun ((C.X b).mulRight_comm i j) m)
  xl_xr_comm i j := by
    ext b m : 2
    simpa using congrArg _ (LinearMap.congr_fun ((C.X b).mulLeft_mulRight_comm i j) m)
  piece a b := ((C.X b).piece a).map (DirectSum.lof k ℤ (fun b => (C.X b).carrier) b)
  isInternal := isInternal_map_lof C.X
  xl_mem i a b m hm := by
    obtain ⟨v, hv, rfl⟩ := hm
    rw [DirectSum.lmap_lof]
    exact ⟨_, (C.X b).smul_mem (X_mem_polyPiece k n i) hv, rfl⟩
  xr_mem i a b m hm := by
    obtain ⟨v, hv, rfl⟩ := hm
    rw [DirectSum.lmap_lof]
    exact ⟨_, (C.X b).op_smul_mem (X_mem_polyPiece k n i) hv, rfl⟩
  d := totalD C
  d_xl i := by
    ext b m : 2
    simpa [totalD_lof] using
      congrArg _ (LinearMap.congr_fun (linear_mulLeft (C.d b (b + 1)) i) m)
  d_xr i := by
    ext b m : 2
    simpa [totalD_lof] using
      congrArg _ (LinearMap.congr_fun (linear_mulRight (C.d b (b + 1)) i) m)
  d_mem a b m hm := by
    obtain ⟨v, hv, rfl⟩ := hm
    rw [totalD_lof]
    exact ⟨_, (C.d b (b + 1)).2.2.2 a v hv, rfl⟩
  d_comp_d := by
    ext b m : 2
    have h : linear (C.d (b + 1) (b + 1 + 1)) (linear (C.d b (b + 1)) m) = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val (C.d_comp_d b (b + 1) (b + 1 + 1))) m
    simp [totalD_lof, h]

/-- The inclusion of a term of a complex into the direct sum of its terms. -/
def summand (C : CochainComplex (GradedBimodule k n) ℤ) (b : ℤ) :
    (C.X b).carrier →ₗ[k] (total C).carrier :=
  DirectSum.lof k ℤ (fun b => (C.X b).carrier) b

/-- A property of the elements of the direct sum of the terms that holds for the elements of the
terms and is preserved by sums holds for all elements. -/
theorem total_induction {C : CochainComplex (GradedBimodule k n) ℤ}
    {motive : (total C).carrier → Prop} (summand : ∀ b m, motive (summand C b m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : (total C).carrier) : motive x :=
  DirectSum.induction_on (motive := motive) (show DirectSum ℤ fun b => (C.X b).carrier from x)
    ((congrArg motive (map_zero _)).mp (summand 0 0)) summand add

variable (k n) in
/-- The complexes of graded bimodules of the library, as the objects of a category whose morphisms
are the chain maps of degree zero. -/
structure BigradedComplex where
  /-- The complex of graded bimodules. -/
  complex : BimoduleComplex k n

instance : Category (BigradedComplex k n) where
  Hom M N := {f : M.complex.carrier →ₗ[k] N.complex.carrier //
    M.complex.IsHom N.complex 0 f ∧ f ∘ₗ M.complex.d = N.complex.d ∘ₗ f}
  id M := ⟨LinearMap.id, ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by rwa [add_zero]⟩, rfl⟩
  comp {L M N} f g := ⟨g.1 ∘ₗ f.1,
    ⟨fun i => by rw [LinearMap.comp_assoc, f.2.1.1, ← LinearMap.comp_assoc, g.2.1.1,
        LinearMap.comp_assoc],
      fun i => by rw [LinearMap.comp_assoc, f.2.1.2.1, ← LinearMap.comp_assoc, g.2.1.2.1,
        LinearMap.comp_assoc],
      fun a b m hm => by simpa using g.2.1.2.2 a _ _ (f.2.1.2.2 a b m hm)⟩,
    by rw [LinearMap.comp_assoc, f.2.2, ← LinearMap.comp_assoc, g.2.2, LinearMap.comp_assoc]⟩

variable (k n) in
/-- The direct sum of the terms, as a functor on the complexes of graded bimodules. -/
def totalFunctor : CochainComplex (GradedBimodule k n) ℤ ⥤ BigradedComplex k n where
  obj C := ⟨total C⟩
  map {C D} f := ⟨DirectSum.lmap fun b => linear (f.f b), ⟨fun i => by
      change DirectSum.lmap (fun b => linear (f.f b)) ∘ₗ DirectSum.lmap _ =
        DirectSum.lmap _ ∘ₗ DirectSum.lmap (fun b => linear (f.f b))
      ext b m : 2
      simpa using congrArg _ (LinearMap.congr_fun (linear_mulLeft (f.f b) i) m), fun i => by
      change DirectSum.lmap (fun b => linear (f.f b)) ∘ₗ DirectSum.lmap _ =
        DirectSum.lmap _ ∘ₗ DirectSum.lmap (fun b => linear (f.f b))
      ext b m : 2
      simpa using congrArg _ (LinearMap.congr_fun (linear_mulRight (f.f b) i) m),
      fun a b m hm => by
        obtain ⟨v, hv, rfl⟩ := hm
        rw [add_zero]
        exact ⟨_, (f.f b).2.2.2 a v hv,
          (DirectSum.lmap_lof (fun b => linear (f.f b)) b v).symm⟩⟩, by
    change DirectSum.lmap (fun b => linear (f.f b)) ∘ₗ totalD C =
      totalD D ∘ₗ DirectSum.lmap (fun b => linear (f.f b))
    ext b m : 2
    have h : linear (f.f (b + 1)) (linear (C.d b (b + 1)) m) =
        linear (D.d b (b + 1)) (linear (f.f b) m) :=
      (DFunLike.congr_fun (congrArg Subtype.val (f.comm b (b + 1))) m).symm
    simp [totalD_lof, h]⟩
  map_id C := Subtype.ext <| by
    refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
    exact DirectSum.lmap_lof (fun b => linear (HomologicalComplex.Hom.f (𝟙 C) b)) b m
  map_comp {C D E} f g := Subtype.ext <| by
    refine DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_
    change DirectSum.lmap _ _ = DirectSum.lmap _ (DirectSum.lmap _ _)
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
    rfl

instance : (totalFunctor k n).Faithful where
  map_injective {C D f g} h := by
    refine HomologicalComplex.hom_ext _ _ fun b => Subtype.ext (AddMonoidHom.ext fun m => ?_)
    have h1 := LinearMap.congr_fun (congrArg Subtype.val h)
      (DirectSum.lof k ℤ (fun b => (C.X b).carrier) b m)
    change DirectSum.lmap _ _ = DirectSum.lmap _ _ at h1
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof] at h1
    exact Internal.lof_injective _ b h1

/-- A linear map between direct sums of graded modules that preserves the bidegrees respects the
summands. -/
theorem apply_lof_eq_lof_component {V W : ℤ → GradedBimodule k n}
    (ψ : (DirectSum ℤ fun b => (V b).carrier) →ₗ[k] DirectSum ℤ fun b => (W b).carrier)
    (hψ : ∀ a b, ∀ v ∈ (V b).piece a, ∃ w ∈ (W b).piece a,
      DirectSum.lof k ℤ (fun b => (W b).carrier) b w =
        ψ (DirectSum.lof k ℤ (fun b => (V b).carrier) b v))
    (b : ℤ) (m : (V b).carrier) :
    ψ (DirectSum.lof k ℤ (fun b => (V b).carrier) b m) =
      DirectSum.lof k ℤ (fun b => (W b).carrier) b
        (DirectSum.component k ℤ (fun b => (W b).carrier) b
          (ψ (DirectSum.lof k ℤ (fun b => (V b).carrier) b m))) := by
  have h : ψ ∘ₗ DirectSum.lof k ℤ (fun b => (V b).carrier) b =
      DirectSum.lof k ℤ (fun b => (W b).carrier) b ∘ₗ
        DirectSum.component k ℤ (fun b => (W b).carrier) b ∘ₗ
          ψ ∘ₗ DirectSum.lof k ℤ (fun b => (V b).carrier) b := by
    refine Internal.ext_of_isInternal _ (V b).isInternal fun a v hv => ?_
    obtain ⟨w, -, hw⟩ := hψ a b v hv
    simp only [LinearMap.comp_apply]
    rw [← hw, DirectSum.component.lof_self]
  exact LinearMap.congr_fun h m

instance : (totalFunctor k n).Full where
  map_surjective {C D} φ := by
    let ψ : (DirectSum ℤ fun b => (C.X b).carrier) →ₗ[k] DirectSum ℤ fun b => (D.X b).carrier :=
      φ.1
    have hp : ∀ a b, ∀ v ∈ (C.X b).piece a, ∃ w ∈ (D.X b).piece a,
        DirectSum.lof k ℤ (fun b => (D.X b).carrier) b w =
          ψ (DirectSum.lof k ℤ (fun b => (C.X b).carrier) b v) := fun a b v hv => by
      have h := φ.2.1.2.2 a b _ ⟨v, hv, rfl⟩
      rw [add_zero] at h
      exact h
    have key := apply_lof_eq_lof_component ψ hp
    let g (b : ℤ) : (C.X b).carrier →ₗ[k] (D.X b).carrier :=
      DirectSum.component k ℤ (fun b => (D.X b).carrier) b ∘ₗ ψ ∘ₗ
        DirectSum.lof k ℤ (fun b => (C.X b).carrier) b
    have hg (b : ℤ) (m : (C.X b).carrier) :
        ψ (DirectSum.lof k ℤ (fun b => (C.X b).carrier) b m) =
          DirectSum.lof k ℤ (fun b => (D.X b).carrier) b (g b m) := key b m
    have hcomm (x : ∀ b, (C.X b).carrier →ₗ[k] (C.X b).carrier)
        (y : ∀ b, (D.X b).carrier →ₗ[k] (D.X b).carrier)
        (hxy : ψ ∘ₗ DirectSum.lmap x = DirectSum.lmap y ∘ₗ ψ) (b : ℤ) (m : (C.X b).carrier) :
        g b (x b m) = y b (g b m) := by
      have h := LinearMap.congr_fun hxy (DirectSum.lof k ℤ (fun b => (C.X b).carrier) b m)
      simp only [LinearMap.comp_apply] at h
      rw [DirectSum.lmap_lof, hg, hg, DirectSum.lmap_lof] at h
      exact Internal.lof_injective _ b h
    let f (b : ℤ) : C.X b ⟶ D.X b :=
      homMk (g b) (fun i => hcomm (fun b => (C.X b).mulLeft i) (fun b => (D.X b).mulLeft i)
          (φ.2.1.1 i) b)
        (fun i => hcomm (fun b => (C.X b).mulRight i) (fun b => (D.X b).mulRight i)
          (φ.2.1.2.1 i) b) fun a m hm => by
        obtain ⟨w, hw, h⟩ := hp a b m hm
        rw [hg] at h
        rwa [← Internal.lof_injective _ b h]
    refine ⟨{ f := f, comm' := fun i j hij => ?_ }, ?_⟩
    · obtain rfl : i + 1 = j := hij
      refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
      have h := LinearMap.congr_fun φ.2.2 (DirectSum.lof k ℤ (fun b => (C.X b).carrier) i m)
      change ψ (totalD C _) = totalD D (ψ _) at h
      rw [totalD_lof, hg, hg, totalD_lof] at h
      exact (Internal.lof_injective _ (i + 1) h).symm
    · refine Subtype.ext (DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_)
      exact (DirectSum.lmap_lof (fun b => linear (f b)) b m).trans (hg b m).symm

/-! ### The terms of a complex -/

variable (M : BimoduleComplex k n)

/-- The part of homological degree `b` of a complex of graded bimodules. -/
def row (b : ℤ) : Submodule k M.carrier :=
  ⨆ a, M.piece a b

/-- An element of bidegree `(a, b)` has homological degree `b`. -/
theorem mem_row {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) : m ∈ row M b :=
  Submodule.mem_iSup_of_mem a hm

/-- A linear map that raises the internal degree by a constant preserves the parts of a given
homological degree. -/
theorem map_mem_row {f : M.carrier →ₗ[k] M.carrier} {c b b' : ℤ}
    (hf : ∀ a m, m ∈ M.piece a b → f m ∈ M.piece (a + c) b') {m : M.carrier} (hm : m ∈ row M b) :
    f m ∈ row M b' := by
  have h : row M b ≤ (row M b').comap f := iSup_le fun a m hm => mem_row M (hf a m hm)
  exact h hm

/-- The left action of a polynomial preserves the homological degrees. -/
theorem lact_mem_row (f : MvPolynomial (Fin n) k) {b : ℤ} {m : M.carrier} (hm : m ∈ row M b) :
    M.lact f m ∈ row M b := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => rw [BimoduleComplex.lact_C]; exact Submodule.smul_mem _ c hm
  | add p q hp hq => rw [map_add]; exact add_mem (hp hm) (hq hm)
  | mul_X p i hp =>
    rw [BimoduleComplex.lact_mul_X]
    exact hp (map_mem_row M (fun a m hm => M.xl_mem i a b m hm) hm)

/-- The right action of a polynomial preserves the homological degrees. -/
theorem ract_mem_row (f : MvPolynomial (Fin n) k) {b : ℤ} {m : M.carrier} (hm : m ∈ row M b) :
    M.ract f m ∈ row M b := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => rw [BimoduleComplex.ract_C]; exact Submodule.smul_mem _ c hm
  | add p q hp hq => rw [map_add]; exact add_mem (hp hm) (hq hm)
  | mul_X p i hp =>
    rw [BimoduleComplex.ract_mul_X]
    exact hp (map_mem_row M (fun a m hm => M.xr_mem i a b m hm) hm)

/-- The left action of the polynomials on the part of homological degree `b`. -/
def rowLeft (b : ℤ) : MvPolynomial (Fin n) k →ₐ[k] Module.End k (row M b) where
  toFun f := (M.lact f).restrict fun _ hm => lact_mem_row M f hm
  map_one' := by ext m; simp
  map_mul' f g := by ext m; simp
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp
  commutes' c := by ext m; simp

/-- The right action of the polynomials on the part of homological degree `b`. -/
def rowRight (b : ℤ) : MvPolynomial (Fin n) k →ₐ[k] Module.End k (row M b) where
  toFun f := (M.ract f).restrict fun _ hm => ract_mem_row M f hm
  map_one' := by ext m; simp
  map_mul' f g := by ext m; simp
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp
  commutes' c := by ext m; simp

/-- The left and the right actions of the polynomials commute. -/
theorem lact_ract_comm (f g : MvPolynomial (Fin n) k) (m : M.carrier) :
    M.lact f (M.ract g m) = M.ract g (M.lact f m) :=
  (BimoduleComplex.comp_lact M M (M.ract g) (fun i m =>
    (BimoduleComplex.comp_ract M M (M.xl i) (fun j m => M.xl_xr_comm_apply i j m) g m).symm)
      f m).symm

/-- The parts of bidegree `(a, b)` decompose the part of homological degree `b`. -/
theorem isInternal_row (b : ℤ) :
    DirectSum.IsInternal fun a => (M.piece a b).comap (row M b).subtype := by
  refine Internal.isInternal_of_proj _ (eq_top_iff.mpr fun m _ => ?_)
    (fun a => (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b) ∘ₗ
      (row M b).subtype).codRestrict (row M b) fun m =>
        mem_row M (Internal.proj_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b) m.1))
    (fun a m hm => Subtype.ext ?_) fun a a' hne m hm => Subtype.ext ?_
  · have h : row M b ≤ (⨆ a, (M.piece a b).comap (row M b).subtype).map (row M b).subtype := by
      refine iSup_le fun a m hm => ⟨⟨m, mem_row M hm⟩, ?_, rfl⟩
      exact Submodule.mem_iSup_of_mem a hm
    obtain ⟨m', hm', h'⟩ := h m.2
    rwa [← Subtype.ext h']
  · exact Internal.proj_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal hm
  · exact Internal.proj_of_mem_ne (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (j := (a', b))
      (fun h => hne (congrArg Prod.fst h)) hm

/-- The part of homological degree `b` of a complex of graded bimodules, as a graded bimodule. -/
def term (b : ℤ) : GradedBimodule k n where
  carrier := row M b
  left := Module.compHom (row M b) (rowLeft M b).toRingHom
  right := Module.compHom (row M b) ((rowRight M b).toRingHom.comp
    (RingEquiv.toOpposite (MvPolynomial (Fin n) k)).symm.toRingHom)
  leftTower :=
    letI := Module.compHom (row M b) (rowLeft M b).toRingHom
    ⟨fun c f m => LinearMap.congr_fun (map_smul (rowLeft M b) c f) m⟩
  rightTower :=
    letI := Module.compHom (row M b) ((rowRight M b).toRingHom.comp
      (RingEquiv.toOpposite (MvPolynomial (Fin n) k)).symm.toRingHom)
    ⟨fun c f m => LinearMap.congr_fun (map_smul (rowRight M b) c f.unop) m⟩
  smulComm :=
    letI := Module.compHom (row M b) (rowLeft M b).toRingHom
    letI := Module.compHom (row M b) ((rowRight M b).toRingHom.comp
      (RingEquiv.toOpposite (MvPolynomial (Fin n) k)).symm.toRingHom)
    ⟨fun f g m => Subtype.ext (lact_ract_comm M f g.unop m)⟩
  piece a := (M.piece a b).comap (row M b).subtype
  isInternal := isInternal_row M b
  smul_mem {a a' f m} hf hm := M.algHom_mem_piece M.lact (fun i a b m hm => by
    rw [BimoduleComplex.lact, BimoduleComplex.polyAct_X]
    exact M.xl_mem i a b m hm) hf hm
  op_smul_mem {a a' f m} hf hm := M.algHom_mem_piece M.ract (fun i a b m hm => by
    rw [BimoduleComplex.ract, BimoduleComplex.polyAct_X]
    exact M.xr_mem i a b m hm) hf hm

/-- The differential of a complex of graded bimodules between two consecutive terms. -/
def termMap (b : ℤ) : term M b ⟶ term M (b + 1) :=
  homMk (M := term M b) (N := term M (b + 1))
    ((M.d.restrict fun _ hm => map_mem_row M (c := 0) (fun a m hm => by
      rw [add_zero]
      exact M.d_mem a b m hm) hm : row M b →ₗ[k] row M (b + 1)))
    (fun i m => Subtype.ext (BimoduleComplex.comp_lact M M M.d (fun i m => M.d_xl_apply i m) _ m.1))
    (fun i m => Subtype.ext (BimoduleComplex.comp_ract M M M.d (fun i m => M.d_xr_apply i m) _ m.1))
    fun a m hm => M.d_mem a b m.1 hm

/-- A complex of graded bimodules as the sequence of its terms. -/
def terms : CochainComplex (GradedBimodule k n) ℤ :=
  CochainComplex.of (term M) (termMap M) fun _ =>
    Subtype.ext (AddMonoidHom.ext fun m => Subtype.ext (M.d_d_apply m.1))

/-- The parts of the homological degrees decompose a complex of graded bimodules. -/
theorem isInternal_rows : DirectSum.IsInternal (row M) := by
  refine Internal.isInternal_of_proj _ (eq_top_iff.mpr ?_)
    (fun b => Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
      fun p => if p.2 = b then 1 else 0) (fun b => ?_) fun b b' hne => ?_
  · rw [← M.isInternal.submodule_iSup_eq_top]
    exact iSup_le fun p => le_trans (fun m hm => mem_row M hm) (le_iSup (row M) p.2)
  · have h : row M b ≤ LinearMap.eqLocus (Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2)
        M.isInternal fun p => if p.2 = b then 1 else 0) LinearMap.id := by
      refine iSup_le fun a m hm => ?_
      rw [LinearMap.mem_eqLocus, Internal.scale_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2)
        M.isInternal _ (i := (a, b)) hm, if_pos rfl, one_smul]
      rfl
    exact h
  · have h : row M b' ≤ LinearMap.ker (Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2)
        M.isInternal fun p => if p.2 = b then 1 else 0) := by
      refine iSup_le fun a m hm => ?_
      rw [LinearMap.mem_ker, Internal.scale_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2)
        M.isInternal _ (i := (a, b')) hm, if_neg (Ne.symm hne), zero_smul]
    exact h

/-- An isomorphism of complexes of graded bimodules is given by a linear equivalence that respects
the multiplications by the variables, the bidegrees and the differentials. -/
def BigradedComplex.isoMk {M N : BigradedComplex k n}
    (e : M.complex.carrier ≃ₗ[k] N.complex.carrier)
    (hl : ∀ i m, e (M.complex.xl i m) = N.complex.xl i (e m))
    (hr : ∀ i m, e (M.complex.xr i m) = N.complex.xr i (e m))
    (hp : ∀ a b m, m ∈ M.complex.piece a b ↔ e m ∈ N.complex.piece a b)
    (hd : ∀ m, e (M.complex.d m) = N.complex.d (e m)) : M ≅ N where
  hom := ⟨e.toLinearMap, ⟨fun i => LinearMap.ext (hl i), fun i => LinearMap.ext (hr i),
    fun a b m hm => by rw [add_zero]; exact (hp a b m).mp hm⟩, LinearMap.ext hd⟩
  inv := ⟨e.symm.toLinearMap, ⟨fun i => LinearMap.ext fun m => by
      change e.symm (N.complex.xl i m) = M.complex.xl i (e.symm m)
      rw [LinearEquiv.symm_apply_eq, hl, LinearEquiv.apply_symm_apply],
    fun i => LinearMap.ext fun m => by
      change e.symm (N.complex.xr i m) = M.complex.xr i (e.symm m)
      rw [LinearEquiv.symm_apply_eq, hr, LinearEquiv.apply_symm_apply],
    fun a b m hm => by
      rw [add_zero]
      exact (hp a b _).mpr (by simpa using hm)⟩, LinearMap.ext fun m => by
      change e.symm (N.complex.d m) = M.complex.d (e.symm m)
      rw [LinearEquiv.symm_apply_eq, hd, LinearEquiv.apply_symm_apply]⟩
  hom_inv_id := Subtype.ext (LinearMap.ext fun m => e.symm_apply_apply m)
  inv_hom_id := Subtype.ext (LinearMap.ext fun m => e.apply_symm_apply m)

/-- The direct sum of the terms of a complex of graded bimodules is the complex. -/
def sumEquiv : (DirectSum ℤ fun b => row M b) ≃ₗ[k] M.carrier :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (row M)) (isInternal_rows M)

/-- The element of a complex that belongs to an element of one of its terms. -/
theorem sumEquiv_lof (b : ℤ) (m : row M b) :
    sumEquiv M (DirectSum.lof k ℤ (fun b => row M b) b m) = m.1 :=
  DirectSum.coeLinearMap_lof (row M) b m

/-- The sum of the terms respects the left actions of the variables. -/
theorem sumEquiv_xl (i : Fin n) (x : DirectSum ℤ fun b => row M b) :
    sumEquiv M ((total (terms M)).xl i x) = M.xl i (sumEquiv M x) := by
  refine LinearMap.congr_fun (f := (sumEquiv M).toLinearMap ∘ₗ (total (terms M)).xl i)
    (g := M.xl i ∘ₗ (sumEquiv M).toLinearMap)
    (DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_) x
  refine (congrArg (sumEquiv M)
    (DirectSum.lmap_lof (fun b => (term M b).mulLeft i) b m)).trans ?_
  refine (sumEquiv_lof M b _).trans (Eq.trans ?_ (congrArg (M.xl i) (sumEquiv_lof M b m).symm))
  exact LinearMap.congr_fun (BimoduleComplex.polyAct_X M.xl M.xl_comm i) m.1

/-- The sum of the terms respects the right actions of the variables. -/
theorem sumEquiv_xr (i : Fin n) (x : DirectSum ℤ fun b => row M b) :
    sumEquiv M ((total (terms M)).xr i x) = M.xr i (sumEquiv M x) := by
  refine LinearMap.congr_fun (f := (sumEquiv M).toLinearMap ∘ₗ (total (terms M)).xr i)
    (g := M.xr i ∘ₗ (sumEquiv M).toLinearMap)
    (DirectSum.linearMap_ext _ fun b => LinearMap.ext fun m => ?_) x
  refine (congrArg (sumEquiv M)
    (DirectSum.lmap_lof (fun b => (term M b).mulRight i) b m)).trans ?_
  refine (sumEquiv_lof M b _).trans (Eq.trans ?_ (congrArg (M.xr i) (sumEquiv_lof M b m).symm))
  exact LinearMap.congr_fun (BimoduleComplex.polyAct_X M.xr M.xr_comm i) m.1

/-- The sum of the terms respects the differentials. -/
theorem sumEquiv_d (x : DirectSum ℤ fun b => row M b) :
    sumEquiv M (totalD (terms M) x) = M.d (sumEquiv M x) := by
  have h (b : ℤ) (m : (term M b).carrier) :
      totalD (terms M) (DirectSum.lof k ℤ (fun b => (term M b).carrier) b m) =
        DirectSum.lof k ℤ (fun b => (term M b).carrier) (b + 1) (linear (termMap M b) m) :=
    (totalD_lof (terms M) b m).trans (congrArg (fun f : term M b ⟶ term M (b + 1) =>
      DirectSum.lof k ℤ (fun b => (term M b).carrier) (b + 1) (linear f m))
        (CochainComplex.of_d (term M) (termMap M) b))
  induction x using DirectSum.induction_on with
  | zero =>
    refine ((congrArg (sumEquiv M) (map_zero (totalD (terms M)))).trans (map_zero _)).trans ?_
    rw [map_zero, map_zero]
  | of b m =>
    refine (congrArg (sumEquiv M) (h b m)).trans ((sumEquiv_lof M (b + 1) _).trans ?_)
    exact (congrArg M.d (sumEquiv_lof M b m)).symm
  | add x y hx hy =>
    refine (congrArg (sumEquiv M) (map_add (totalD (terms M)) x y)).trans ?_
    refine (map_add (sumEquiv M) _ _).trans ((congrArg₂ (· + ·) hx hy).trans ?_)
    rw [map_add, map_add]

/-- The sum of the terms respects the bidegrees. -/
theorem mem_total_terms_piece_iff (a b : ℤ) (x : DirectSum ℤ fun b => row M b) :
    x ∈ (total (terms M)).piece a b ↔ sumEquiv M x ∈ M.piece a b := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (congrArg (· ∈ M.piece a b) (sumEquiv_lof M b v)).mpr hv
  · intro hx
    refine ⟨⟨sumEquiv M x, mem_row M hx⟩, hx, (sumEquiv M).injective ?_⟩
    exact sumEquiv_lof M b _

/-- A complex of graded bimodules is the direct sum of its terms. -/
def totalTermsIso : (totalFunctor k n).obj (terms M) ≅ ⟨M⟩ :=
  BigradedComplex.isoMk (M := ⟨total (terms M)⟩) (N := ⟨M⟩) (sumEquiv M) (sumEquiv_xl M)
    (sumEquiv_xr M) (mem_total_terms_piece_iff M) (sumEquiv_d M)

instance : (totalFunctor k n).EssSurj where
  mem_essImage M := ⟨terms M.complex, ⟨totalTermsIso M.complex⟩⟩

instance : (totalFunctor k n).IsEquivalence where

variable (k n) in
/-- The complexes of graded bimodules of the library are the cochain complexes in the category of
graded bimodules. -/
def complexEquivalence : CochainComplex (GradedBimodule k n) ℤ ≌ BigradedComplex k n :=
  (totalFunctor k n).asEquivalence

/-- **A complex of graded bimodules of the library** is the direct sum of the terms of a cochain
complex in the category of graded bimodules, which is unique up to isomorphism. -/
theorem exists_total_iso_iff (M : BimoduleComplex k n) :
    ∃ C : CochainComplex (GradedBimodule k n) ℤ, ∀ C' : CochainComplex (GradedBimodule k n) ℤ,
      Nonempty ((⟨total C'⟩ : BigradedComplex k n) ≅ ⟨M⟩) ↔ Nonempty (C' ≅ C) :=
  ⟨terms M, fun _ => ⟨fun ⟨e⟩ => ⟨(totalFunctor k n).preimageIso (e ≪≫ (totalTermsIso M).symm)⟩,
    fun ⟨e⟩ => ⟨(totalFunctor k n).mapIso e ≪≫ totalTermsIso M⟩⟩⟩

end Checks.SoergelComplexes
