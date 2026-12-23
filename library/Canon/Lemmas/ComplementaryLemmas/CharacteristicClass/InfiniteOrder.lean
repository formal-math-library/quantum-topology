/-
The order of the first Chern class of the canonical line bundle.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Canon.Lemmas.ComplementaryLemmas.CharacteristicClass.PuncturedSpace
import Canon.Lemmas.ComplementaryLemmas.CharacteristicClass.TautologicalLine
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The first Chern class of the canonical line bundle has infinite order

The nonzero vectors of the canonical line bundle `γ` over `CP^∞` are the nonzero vectors of `ℂ^∞`,
and these are contractible.  So a multiple of the Thom class that vanishes on the zero section is
zero, and restricted to a fibre it is a multiple of a generator of `H²(ℂ, ℂ ∖ 0) = ℤ`.

## Main results

* `ComplementaryLemmas.eq_zero_of_smul_chernClass_canonicalLine`: if `k • c₁(γ) = 0`, then `k = 0`.
-/

open CategoryTheory Opposite Bundle TopPair Topology
open FurtherNotions.ReducedSphere
open scoped LinearAlgebra.Projectivization unitInterval

noncomputable section

namespace ComplementaryLemmas

namespace canonicalLine

open ComplementaryLemmas.ComplexInfinity

/-- The nonzero vectors of `ℂ^∞` are the frames of one vector of `ℝ^∞`. -/
def nonzeroHomeomorph :
    {v : ComplexInfinity // v ≠ 0} ≃ₜ StiefelManifold ℝ RealInfinity 1 where
  toFun v := ⟨fun _ => ComplexInfinity.realify v.1,
    linearIndependent_unique_iff.2 ((map_ne_zero_iff _ ComplexInfinity.realify.injective).2 v.2)⟩
  invFun w := ⟨ComplexInfinity.realify.symm (w.1 0),
    (map_ne_zero_iff _ ComplexInfinity.realify.symm.injective).2 (w.2.ne_zero 0)⟩
  left_inv v := by simp
  right_inv w := by
    refine Subtype.ext (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simp
  continuous_toFun := (continuous_pi fun _ =>
    continuous_induced_dom.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    refine ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).congr fun w => ?_
    simp

theorem injective_inclusion : Function.Injective inclusion := by
  rintro ⟨L, v⟩ ⟨L', v'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  subst h₁
  exact congrArg _ (Subtype.ext h₂)

/-- A nonzero vector of a line spans it. -/
theorem mk_eq_of_mem {L : ℙ ℂ ComplexInfinity} {v : ComplexInfinity} (hv : v ≠ 0)
    (h : v ∈ L.submodule) : Projectivization.mk ℂ v hv = L := by
  rw [Projectivization.submodule_eq] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  rw [← L.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hv L.rep_nonzero).2 ⟨a, ha⟩

/-- The nonzero vectors of the canonical line bundle are those of `ℂ^∞`. -/
def nonzeroVectorsHomeomorph :
    nonzeroVectors ComplexLine canonicalLine ≃ₜ {v : ComplexInfinity // v ≠ 0} where
  toFun x := ⟨x.1.2.1, fun h => x.2 (Subtype.ext h)⟩
  invFun v := ⟨⟨Projectivization.mk ℂ v.1 v.2, ⟨v.1, by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _⟩⟩, fun h => v.2 (congrArg Subtype.val h)⟩
  left_inv x := Subtype.ext (injective_inclusion
    (Prod.ext (mk_eq_of_mem (fun h => x.2 (Subtype.ext h)) x.1.2.2) rfl))
  right_inv v := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_inclusion.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (isInducing_inclusion.continuous_iff.2 ?_) _
    exact isQuotientMap_mk.continuous.prodMk continuous_subtype_val

/-- The nonzero vectors of the canonical line bundle are contractible. -/
theorem contractibleSpace_nonzeroVectors :
    ContractibleSpace (nonzeroVectors ComplexLine canonicalLine) :=
  have := StiefelManifold.contractibleSpace 1
  (nonzeroVectorsHomeomorph.trans nonzeroHomeomorph).contractibleSpace

/-- The zero section of the canonical line bundle. -/
abbrev zero : TopCat.of (ℙ ℂ ComplexInfinity) ⟶ TopCat.of (TotalSpace ComplexLine canonicalLine) :=
  TopCat.ofHom ⟨zeroSection ComplexLine canonicalLine, Trivialization.continuous_zeroSection ℂ⟩

/-- The canonical line bundle deforms onto its zero section. -/
theorem pull_zero_bijective (T : CohomologyTheory.{0}) (n : ℤ) :
    Function.Bijective (pull T n zero) := by
  let p : TopCat.of (TotalSpace ComplexLine canonicalLine) ⟶ TopCat.of (ℙ ℂ ComplexInfinity) :=
    TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩
  refine pull_bijective_of_homotopy (g := p) (TopCat.Homotopy.refl _) ?_
  exact {
    toFun := fun q => ⟨q.2.proj, ((q.1 : ℝ) : ℂ) • q.2.2⟩
    continuous_toFun := by
      have ht : Continuous fun q : I × TotalSpace ComplexLine canonicalLine => ((q.1 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hx := continuous_inclusion.comp
        (continuous_snd (X := I) (Y := TotalSpace ComplexLine canonicalLine))
      exact isInducing_inclusion.continuous_iff.2 (hx.fst.prodMk (ht.smul hx.snd))
    map_zero_left := fun x => congrArg (TotalSpace.mk x.proj) (by simp)
    map_one_left := fun x => congrArg (TotalSpace.mk x.proj) (by simp) }

end canonicalLine

/-- A map of pairs with a retraction induces a retraction of the groups. -/
theorem map_map_eq_self (T : CohomologyTheory.{0}) {m : ℤ} {P Q : TopPair.{0}} (g : P ⟶ Q)
    (f : Q ⟶ P) (h : g ≫ f = 𝟙 P) (x : (T.A m).obj (op P)) :
    ((T.A m).map g.op).hom (((T.A m).map f.op).hom x) = x := by
  have h' : (T.A m).map f.op ≫ (T.A m).map g.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun φ => AddCommGrpCat.Hom.hom φ x) h'

section Fibre

variable {B : Type} [TopologicalSpace B] {n : ℕ} (E : B → Type) [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin n)) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace ℂ (Fin n)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin n)) E]

/-- The fibre of a complex vector bundle over `b` as image of `ℂⁿ`. -/
def toFibre (b : B) : puncturedPair (EuclideanSpace ℂ (Fin n)) ⟶
    fiberPair (EuclideanSpace ℂ (Fin n)) E b :=
  let φ := (trivializationAt (EuclideanSpace ℂ (Fin n)) E b).continuousLinearEquivAt ℂ b
    (mem_baseSet_trivializationAt _ E b)
  have h : Continuous fun z => (⟨b, φ.symm z⟩ : TotalSpace (EuclideanSpace ℂ (Fin n)) E) :=
    (FiberBundle.continuous_totalSpaceMk _ E b).comp φ.symm.continuous
  TopPair.ofHom (TopCat.ofHom ⟨fun z => ⟨⟨b, φ.symm z⟩, rfl⟩, h.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun z => ⟨⟨⟨b, φ.symm z.1⟩, rfl⟩,
        ⟨⟨b, φ.symm z.1⟩, φ.symm.map_ne_zero_iff.2 z.2⟩, rfl⟩,
      ((h.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩)
    (by ext; rfl)

/-- A multiple of the Thom class of a bundle is zero only if the same multiple of the orientation
class is. -/
theorem smul_orientationClass_eq_zero {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T)
    (b : B) {k : ℤ} (h : k • c.thomClass n E = 0) : k • c.orientationClass n = 0 := by
  have h₁ := c.thomClass_fiber_eq n E b (trivializationAt (EuclideanSpace ℂ (Fin n)) E b)
    (mem_baseSet_trivializationAt _ E b)
  have h₂ := congrArg ((T.A _).map (toFibre E b).op).hom h₁
  have h₃ : ((T.A ((2 * n : ℕ) : ℤ)).map (toFibre E b).op).hom
      (((T.A _).map (fiberPairIncl (EuclideanSpace ℂ (Fin n)) E b).op).hom (c.thomClass n E)) =
        c.orientationClass n := by
    refine h₂.trans (map_map_eq_self T.toCohomologyTheory _ _ ?_ _)
    have hφ (z : EuclideanSpace ℂ (Fin n)) := ((trivializationAt (EuclideanSpace ℂ (Fin n)) E
      b).continuousLinearEquivAt ℂ b (mem_baseSet_trivializationAt _ E b)).apply_symm_apply z
    ext z
    · exact Subtype.ext (hφ z.1)
    · exact hφ z
  rw [← h₃, ← map_zsmul, ← map_zsmul, h, map_zero, map_zero]

end Fibre

/-- **The first Chern class of the canonical line bundle has infinite order.** -/
theorem eq_zero_of_smul_chernClass_canonicalLine {T : OrdinaryCohomologyWithCup.{0} ℤ}
    (c : ChernClasses T) {k : ℤ} (h : k • c.chernClass 1 1 canonicalLine = 0) : k = 0 := by
  let P := thomPair canonicalLine.ComplexLine canonicalLine
  have h₁ : jStar (T := T.toCohomologyTheory) ((2 * 1 : ℕ) : ℤ) P
      (k • c.thomClass 1 canonicalLine) = 0 := by
    refine (map_zsmul _ k _).trans ?_
    refine (canonicalLine.pull_zero_bijective T.toCohomologyTheory _).1 ?_
    refine (map_zsmul _ k _).trans (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (k • ·) (c.chernClass_self 1 canonicalLine)).symm.trans h
  have := canonicalLine.contractibleSpace_nonzeroVectors
  obtain ⟨x, ⟨F⟩⟩ := id_nullhomotopic (nonzeroVectors canonicalLine.ComplexLine canonicalLine)
  have h₂ : Subsingleton ((incl.op ⋙ T.A 1).obj (op P.snd)) :=
    have := T.subsingleton_coeff 1 one_ne_zero
    (pull_pointAt_bijective (T := T.toCohomologyTheory) (n := 1) (X := P.snd) F x).1.subsingleton
  have h₃ : k • c.thomClass 1 canonicalLine = 0 := by
    obtain ⟨a, ha⟩ := (exact_delta (T := T.toCohomologyTheory) (n := 1) P _).1 h₁
    rw [← ha, Subsingleton.elim a 0]
    exact map_zero _
  have h₄ := smul_orientationClass_eq_zero canonicalLine c x.1.proj h₃
  obtain ⟨e⟩ := nonempty_puncturedPair_addEquiv (V := EuclideanSpace ℂ (Fin 1))
    T.toCohomologyTheory 0 (k := 1)
    (by simp [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 1))])
  let f : (T.A ((2 * 1 : ℕ) : ℤ)).obj (op (puncturedPair (EuclideanSpace ℂ (Fin 1)))) ≃+ ℤ :=
    e.trans T.coeffEquiv
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((c.orientationClass_generates 1).symm ▸ AddSubgroup.mem_top (f.symm 1))
  have h₅ : k • f.symm 1 = 0 := by
    rw [← hm, smul_comm, h₄, smul_zero]
  simpa using congrArg f h₅

end ComplementaryLemmas
