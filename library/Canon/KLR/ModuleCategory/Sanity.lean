import Canon.KLR.ModuleCategory
import Canon.Lemmas.GradedModule.Cokernel
import Canon.Lemmas.KLR.ModuleExamples
import Canon.QuantumGroup.CartanDatum

/-!
# Tests for the categories of graded modules over a Khovanov–Lauda–Rouquier algebra

The morphisms of `R(ν)-mod` are exactly the linear maps that preserve the degree, its
epimorphisms are the surjective morphisms, and its projective objects are the finitely
generated graded modules that are projective over `R(ν)`, equivalently those out of which
every morphism lifts along the surjective morphisms. The regular module is a projective object
of `R(ν)-mod`. Over `R(0) = k` every object of `R(ν)-mod` is finite-dimensional, and the free
module of countably infinite rank is not an object. Over `R(i) = k[x]` the regular module is
not finite-dimensional, the one-dimensional module on which the dot acts by zero is
finite-dimensional and not projective, and multiplication by the dot is linear but not a
morphism. For the matrix of a graph the dots act with degree `2` and the crossings with degree
`-(i · j)`, as for Khovanov and Lauda, and every Cartan datum has a homogeneous matrix.
-/

namespace KLRAlgebra.ModuleCategorySanity

open CategoryTheory GradedModuleCatB

universe u v

/-! ### Objects and morphisms of `R(ν)-mod` -/

section General

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (ν : Multiset I)

/-- A graded module over `R(ν)` underlies an object of `R(ν)-mod` exactly when it is finitely
generated over `R(ν)`. -/
theorem exists_mod_obj_iff (M : GradedModuleCatB (grading c Q ν)) :
    (∃ X : Mod c Q ν, X.obj = M) ↔ Module.Finite (KLRAlgebra Q ν) M :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- The scalars of `k` have degree `0` in `R(ν)`, and they preserve the degree of the elements
of an object of `R(ν)-mod`. -/
theorem algebraMap_smul_mem_deg (M : Mod c Q ν) (r : k) {d : ℤ} {m : M.obj}
    (hm : m ∈ M.obj.deg d) :
    algebraMap k (KLRAlgebra Q ν) r ∈ grading c Q ν 0 ∧
      algebraMap k (KLRAlgebra Q ν) r • m ∈ M.obj.deg d := by
  have h0 : algebraMap k (KLRAlgebra Q ν) r ∈ grading c Q ν 0 :=
    SetLike.algebraMap_mem_graded (grading c Q ν) r
  have h := M.obj.smul_mem h0 hm
  rw [zero_add] at h
  exact ⟨h0, h⟩

/-- A homogeneous element of `R(ν)` of degree `e` sends the component of degree `d` of an
object of `R(ν)-mod` into the component of degree `e + d`. -/
theorem smul_mem_deg (M : Mod c Q ν) {e d : ℤ} {a : KLRAlgebra Q ν} {m : M.obj}
    (ha : a ∈ grading c Q ν e) (hm : m ∈ M.obj.deg d) : a • m ∈ M.obj.deg (e + d) :=
  M.obj.smul_mem ha hm

/-- A morphism of `R(ν)-mod` preserves the degree. -/
theorem hom_apply_mem_deg {M N : Mod c Q ν} (f : M ⟶ N) {d : ℤ} {x : M.obj}
    (hx : x ∈ M.obj.deg d) : f.hom.1 x ∈ N.obj.deg d :=
  hom_mem_deg f.hom hx

/-- Every homomorphism of `R(ν)`-modules that preserves the degree is a morphism of
`R(ν)-mod`, in exactly one way. -/
theorem existsUnique_hom_of_linearMap {M N : Mod c Q ν} (g : M.obj →ₗ[KLRAlgebra Q ν] N.obj)
    (hg : ∀ (d : ℤ) (x : M.obj), x ∈ M.obj.deg d → g x ∈ N.obj.deg d) :
    ∃! f : M ⟶ N, f.hom.1 = g :=
  ⟨ObjectProperty.homMk (ofLinearMap g hg), rfl,
    fun _ hf => ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext hf)⟩

/-- Morphisms of `R(ν)-mod` compose as maps, and the identity is the identity map. -/
theorem comp_hom_apply {M N P : Mod c Q ν} (f : M ⟶ N) (g : N ⟶ P) (x : M.obj) :
    (f ≫ g).hom.1 x = g.hom.1 (f.hom.1 x) ∧ (𝟙 M : M ⟶ M).hom.1 x = x :=
  ⟨rfl, rfl⟩

/-- The epimorphisms of `R(ν)-mod` are its surjective morphisms. -/
theorem epi_iff_surjective {M N : Mod c Q ν} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective f.hom.1 :=
  GradedModuleCatB.epi_iff_surjective (P := isFinitelyGenerated c Q ν)
    (fun g hN => by
      have : Module.Finite (KLRAlgebra Q ν) _ := hN
      exact finite_cokernelObj g) f

/-- The regular module `R(ν)` is finitely generated. -/
theorem isFinitelyGenerated_regular : isFinitelyGenerated c Q ν (regular (grading c Q ν)) :=
  (isFGProjective_regular (𝒜 := grading c Q ν)).1

/-- The component of degree `d` of the regular module, an object of `R(ν)-mod`, is the
component of degree `d` of `R(ν)`, and `R(ν)` acts on it by multiplication on the left. -/
theorem regular_spec (a x : KLRAlgebra Q ν) (d : ℤ) :
    (x ∈ (regular (grading c Q ν)).deg d ↔ x ∈ grading c Q ν d) ∧
      (a • x : regular (grading c Q ν)) = a * x :=
  ⟨Iff.rfl, rfl⟩

end General

/-! ### Finite-dimensional modules -/

section FiniteDimensional

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (ν : Multiset I)

/-- An object of `R(ν)-mod` underlies an object of `R(ν)-fmod` exactly when it is
finite-dimensional over `k`, where a scalar acts through its image in `R(ν)`. -/
theorem exists_fmod_obj_iff (M : Mod c Q ν) :
    (∃ X : FMod c Q ν, X.obj = M) ↔
      Module.Finite k (RestrictScalars k (KLRAlgebra Q ν) M.obj) :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- A graded module over `R(ν)` of finite dimension over `k` is finitely generated over
`R(ν)`: the objects of `R(ν)-fmod` are all the finite-dimensional graded modules. -/
theorem isFinitelyGenerated_of_isFiniteDimensional (M : GradedModuleCatB (grading c Q ν))
    (hM : GradedModuleCatB.isFiniteDimensional k (grading c Q ν) M) :
    isFinitelyGenerated c Q ν M :=
  finite_of_isFiniteDimensional hM

/-- The inclusions of `R(ν)-fmod` and of `R(ν)-pmod` into `R(ν)-mod` are full and faithful:
the morphisms of the three categories are the degree-preserving homomorphisms. -/
theorem full_faithful_ι :
    ((Mod.isFiniteDimensional c Q ν).ι.Full ∧ (Mod.isFiniteDimensional c Q ν).ι.Faithful) ∧
      (Mod.isProjective c Q ν).ι.Full ∧ (Mod.isProjective c Q ν).ι.Faithful :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

/-- A morphism of `R(ν)-fmod` is a morphism of `R(ν)-mod` between the underlying objects. -/
theorem bijective_fmod_hom (X Y : FMod c Q ν) :
    Function.Bijective fun f : X ⟶ Y => f.hom :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- The regular module is an object of `R(ν)-fmod` exactly when `R(ν)` is finite-dimensional
over `k`. -/
theorem isFiniteDimensional_regular_iff (h : isFinitelyGenerated c Q ν (regular (grading c Q ν))) :
    Mod.isFiniteDimensional c Q ν ⟨regular (grading c Q ν), h⟩ ↔
      Module.Finite k (KLRAlgebra Q ν) :=
  isFiniteDimensional_regular_iff_finite

end FiniteDimensional

/-! ### Projective objects -/

section Projective

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (ν : Multiset I)

/-- An object of `R(ν)-mod` underlies an object of `R(ν)-pmod` exactly when it is a projective
object of `R(ν)-mod`. -/
theorem exists_pmod_obj_iff (M : Mod c Q ν) :
    (∃ X : PMod c Q ν, X.obj = M) ↔ Projective M :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- The projective objects of `R(ν)-mod` are the finitely generated graded modules that are
projective as modules over `R(ν)`. -/
theorem isProjective_iff_projective (P : Mod c Q ν) :
    Mod.isProjective c Q ν P ↔ Module.Projective (KLRAlgebra Q ν) P.obj :=
  projective_iff_of_forall_iff_finite (P := isFinitelyGenerated c Q ν) (fun _ => Iff.rfl) P

/-- The projective objects of `R(ν)-mod` are the graded modules that are finitely generated
projective in the sense of `GradedModuleCatB.isFGProjective`. -/
theorem isProjective_iff_isFGProjective (P : Mod c Q ν) :
    Mod.isProjective c Q ν P ↔ isFGProjective (grading c Q ν) P.obj :=
  (isProjective_iff_projective c Q ν P).trans ⟨fun h => ⟨P.property, h⟩, fun h => h.2⟩

/-- The projective objects of `R(ν)-mod` are the objects out of which every morphism lifts
along every surjective morphism of `R(ν)-mod`. -/
theorem isProjective_iff_forall_exists_lift (P : Mod c Q ν) :
    Mod.isProjective c Q ν P ↔ ∀ (M N : Mod c Q ν) (g : M ⟶ N) (f : P ⟶ N),
      Function.Surjective g.hom.1 → ∃ h : P ⟶ M, h ≫ g = f := by
  constructor
  · intro hP M N g f hg
    have : Epi g := (epi_iff_surjective c Q ν g).2 hg
    exact hP.factors f g
  · intro h
    exact ⟨fun {E X} f e _ => h E X e f ((epi_iff_surjective c Q ν e).1 inferInstance)⟩

/-- The regular module `R(ν)` is a projective object of `R(ν)-mod`. -/
theorem isProjective_regular (h : isFinitelyGenerated c Q ν (regular (grading c Q ν))) :
    Mod.isProjective c Q ν ⟨regular (grading c Q ν), h⟩ :=
  (isProjective_iff_isFGProjective c Q ν _).2 isFGProjective_regular

/-- The regular module underlies an object of `R(ν)-pmod`. -/
theorem exists_pmod_obj_regular : ∃ X : PMod c Q ν, X.obj.obj = regular (grading c Q ν) :=
  ⟨⟨⟨regular (grading c Q ν), isFinitelyGenerated_regular c Q ν⟩,
    isProjective_regular c Q ν _⟩, rfl⟩

end Projective

/-! ### No strands: `R(0) = k` -/

section Zero

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- `R(0) = k` sits in degree `0`. -/
theorem grading_zero_eq_bot {d : ℤ} (hd : d ≠ 0) : grading c Q (0 : Multiset I) d = ⊥ :=
  grading_zero_of_ne c Q hd

/-- Over `R(0) = k` every object of `R(0)-mod` is finite-dimensional: `R(0)-fmod` is all of
`R(0)-mod`. -/
theorem isFiniteDimensional_zero (M : Mod c Q (0 : Multiset I)) :
    Mod.isFiniteDimensional c Q 0 M :=
  isFiniteDimensional_of_finite_zero c Q M.obj M.property

/-- The free module of countably infinite rank over `R(0) = k`, placed in degree `0`, is a
graded module that is not finitely generated. -/
theorem not_isFinitelyGenerated_freeCountable :
    ¬ isFinitelyGenerated c Q (0 : Multiset I) (freeCountable c Q) :=
  not_finite_freeCountable c Q

/-- The free module of countably infinite rank over `R(0) = k` does not underlie an object of
`R(0)-mod`. -/
theorem not_exists_mod_obj_freeCountable :
    ¬ ∃ X : Mod c Q (0 : Multiset I), X.obj = freeCountable c Q := fun ⟨X, hX⟩ =>
  not_finite_freeCountable c Q (hX ▸ X.property)

end Zero

/-! ### One strand: `R(i) = k[x]` -/

section One

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (i : I)

/-- When `i · i` is positive, `R(i) = k[x]` has no nonzero element of negative degree. -/
theorem grading_singleton_eq_bot_of_neg (hc : 0 < c i i) {d : ℤ} (hd : d < 0) :
    grading c Q ({i} : Multiset I) d = ⊥ :=
  grading_singleton_eq_bot c Q i hc.ne' fun ⟨n, hn⟩ => by
    have h : 0 ≤ (n : ℤ) * c i i := mul_nonneg (Int.natCast_nonneg n) hc.le
    omega

/-- The dot of `R(i)` sends the component of degree `d` of an object of `R(i)-mod` into the
component of degree `i · i + d`. -/
theorem vertexDot_smul_mem_deg (M : Mod c Q ({i} : Multiset I)) {d : ℤ} {m : M.obj}
    (hm : m ∈ M.obj.deg d) : vertexDot Q i • m ∈ M.obj.deg (c i i + d) :=
  M.obj.smul_mem (vertexDot_mem_grading c Q i) hm

/-- The regular module `R(i) = k[x]` is an object of `R(i)-mod` that is not
finite-dimensional. -/
theorem not_isFiniteDimensional_regular_singleton
    (h : isFinitelyGenerated c Q ({i} : Multiset I) (regular (grading c Q {i}))) :
    ¬ Mod.isFiniteDimensional c Q ({i} : Multiset I) ⟨regular (grading c Q {i}), h⟩ :=
  fun hfd => not_finite_singleton Q i (isFiniteDimensional_regular_iff_finite.1 hfd)

/-- The regular module `R(i) = k[x]` does not underlie an object of `R(i)-fmod`. -/
theorem not_exists_fmod_obj_regular_singleton :
    ¬ ∃ X : FMod c Q ({i} : Multiset I), X.obj.obj = regular (grading c Q {i}) :=
  fun ⟨X, hX⟩ => by
    have h1 : GradedModuleCatB.isFiniteDimensional k (grading c Q {i}) X.obj.obj := X.property
    rw [hX] at h1
    exact not_finite_singleton Q i (isFiniteDimensional_regular_iff_finite.1 h1)

/-- Multiplication by the dot is an endomorphism of the module `R(i)`, but when `i · i` is not
zero no morphism of `R(i)-mod` from the regular module to itself sends `1` to the dot: a
morphism preserves the degree. -/
theorem not_exists_hom_regular_vertexDot (hc : c i i ≠ 0)
    (h : isFinitelyGenerated c Q ({i} : Multiset I) (regular (grading c Q {i}))) :
    (∃ g : KLRAlgebra Q ({i} : Multiset I) →ₗ[KLRAlgebra Q ({i} : Multiset I)]
        KLRAlgebra Q ({i} : Multiset I), g 1 = vertexDot Q i) ∧
      ¬ ∃ f : (⟨regular (grading c Q {i}), h⟩ : Mod c Q ({i} : Multiset I)) ⟶
          ⟨regular (grading c Q {i}), h⟩,
        f.hom.1 (1 : KLRAlgebra Q ({i} : Multiset I)) = vertexDot Q i := by
  refine ⟨⟨LinearMap.toSpanSingleton _ _ (vertexDot Q i), one_smul _ _⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : (1 : KLRAlgebra Q ({i} : Multiset I)) ∈ (regular (grading c Q {i})).deg 0 :=
    mem_regular_deg.2 (one_mem_grading c Q {i})
  have h2 := hom_mem_deg f.hom h1
  rw [hf] at h2
  have h3 : vertexDot Q i ∈ (regular (grading c Q {i})).deg (c i i) :=
    vertexDot_mem_grading c Q i
  have h4 : (vertexDot Q i : regular (grading c Q {i})) = 0 :=
    eq_zero_of_mem_deg_of_mem_deg _ hc h3 h2
  exact vertexDot_ne_zero Q i h4

end One

/-! ### The one-dimensional module of `R(i)` -/

section VertexSimple

variable {I k : Type u} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] (i : I)

/-- The one-dimensional module of `R(i)`, placed in degree `0`, is finitely generated. -/
theorem isFinitelyGenerated_vertexSimple :
    isFinitelyGenerated c Q ({i} : Multiset I) (vertexSimple c Q i) :=
  finite_vertexSimple c Q i

/-- The one-dimensional module of `R(i)` sits in degree `0`, and the dot acts on it by
zero. -/
theorem vertexSimple_spec (m : vertexSimple c Q i) :
    m ∈ (vertexSimple c Q i).deg 0 ∧ vertexDot Q i • m = 0 :=
  ⟨GradedModule.mem_concentratedAt_self 0 _, vertexDot_smul_vertexSimple c Q i m⟩

/-- The one-dimensional module of `R(i)` is finite-dimensional. -/
theorem isFiniteDimensional_vertexSimple
    (h : isFinitelyGenerated c Q ({i} : Multiset I) (vertexSimple c Q i)) :
    Mod.isFiniteDimensional c Q ({i} : Multiset I) ⟨vertexSimple c Q i, h⟩ :=
  KLRAlgebra.isFiniteDimensional_vertexSimple c Q i

/-- The one-dimensional module of `R(i) = k[x]` is not a projective object of `R(i)-mod`. -/
theorem not_isProjective_vertexSimple
    (h : isFinitelyGenerated c Q ({i} : Multiset I) (vertexSimple c Q i)) :
    ¬ Mod.isProjective c Q ({i} : Multiset I) ⟨vertexSimple c Q i, h⟩ := fun hP =>
  not_projective_vertexSimple c Q i ((isProjective_iff_projective c Q {i} _).1 hP)

/-- The one-dimensional module of `R(i)` underlies an object of `R(i)-fmod` and no object of
`R(i)-pmod`: the two subcategories of `R(i)-mod` are different. -/
theorem exists_fmod_obj_vertexSimple :
    (∃ X : FMod c Q ({i} : Multiset I), X.obj.obj = vertexSimple c Q i) ∧
      ¬ ∃ X : PMod c Q ({i} : Multiset I), X.obj.obj = vertexSimple c Q i := by
  refine ⟨⟨⟨⟨vertexSimple c Q i, finite_vertexSimple c Q i⟩,
    KLRAlgebra.isFiniteDimensional_vertexSimple c Q i⟩, rfl⟩, ?_⟩
  rintro ⟨X, hX⟩
  have h1 := (isProjective_iff_projective c Q {i} X.obj).1 X.property
  rw [hX] at h1
  exact not_projective_vertexSimple c Q i h1

end VertexSimple

/-! ### The algebras of a graph -/

section Graph

variable {I : Type u} {k : Type v} [Field k] (G : SimpleGraph I) (ν : Multiset I)

/-- For the matrix and the form of a graph, the setting of Khovanov and Lauda, a dot sends
the component of degree `d` of an object of `R(ν)-mod` into the component of degree
`2 + d`. -/
theorem dot_smul_mem_deg_graph (M : Mod (graphForm G) (graphDatum (k := k) G) ν)
    (a : Fin (Multiset.card ν)) (s : Seq ν) {d : ℤ} {m : M.obj} (hm : m ∈ M.obj.deg d) :
    dot (graphDatum (k := k) G) a s • m ∈ M.obj.deg (2 + d) := by
  have h := M.obj.smul_mem (dot_mem_grading (graphForm G) (graphDatum (k := k) G) ν a s) hm
  have h2 : graphForm G (s a) (s a) = 2 := by simp [graphForm]
  rwa [h2] at h

/-- For the matrix and the form of a graph, a crossing of two strands whose colours are
joined by an edge sends the component of degree `d` into the component of degree `1 + d`,
and a crossing of two strands of the same colour into the component of degree `-2 + d`. -/
theorem cross_smul_mem_deg_graph (M : Mod (graphForm G) (graphDatum (k := k) G) ν)
    (a : Fin (Multiset.card ν - 1)) (s : Seq ν) {d : ℤ} {m : M.obj} (hm : m ∈ M.obj.deg d) :
    (G.Adj (s (lo a)) (s (hi a)) → cross (graphDatum (k := k) G) a s • m ∈ M.obj.deg (1 + d)) ∧
      (s (lo a) = s (hi a) → cross (graphDatum (k := k) G) a s • m ∈ M.obj.deg (-2 + d)) := by
  classical
  have h := M.obj.smul_mem (cross_mem_grading (graphForm G) (graphDatum (k := k) G) ν a s) hm
  constructor
  · intro hadj
    have h2 : graphForm G (s (lo a)) (s (hi a)) = -1 := by
      simp [graphForm, hadj, hadj.ne]
    rwa [h2, neg_neg] at h
  · intro heq
    have h2 : graphForm G (s (lo a)) (s (hi a)) = 2 := by
      simp [graphForm, heq]
    rwa [h2] at h

end Graph

/-! ### Cartan data -/

section CartanDatum

variable {I : Type u} {k : Type v} [Field k]

/-- For every Cartan datum, with Cartan matrix `a` and form `i · j`, the matrix with the
entries `Q i j = u ^ (-a i j) + v ^ (-a j i)` is homogeneous for the form, so that the
categories of graded modules are defined for the Khovanov–Lauda–Rouquier algebras of every
Cartan datum, in which a dot on a strand coloured `i` has degree `i · i`. -/
theorem isHomogeneous_cartanDatum (C : QuantumGroup.CartanDatum I) :
    IsHomogeneous C.pairing fun i j =>
      (MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat :
        MvPolynomial (Fin 2) k) := by
  intro i j hij m hm
  have hi : ((-C.cartan i j).toNat : ℤ) = -C.cartan i j :=
    Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos i j hij))
  have hj : ((-C.cartan j i).toNat : ℤ) = -C.cartan j i :=
    Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos j i (Ne.symm hij)))
  have hs := C.symm i j
  have hm' := MvPolynomial.support_add hm
  rw [MvPolynomial.support_X_pow, MvPolynomial.support_X_pow, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_singleton] at hm'
  unfold QuantumGroup.CartanDatum.pairing
  rw [C.cartan_diag i, C.cartan_diag j]
  rcases hm' with rfl | rfl
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), hi]
    push_cast
    linarith
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), hj]
    push_cast
    linarith

end CartanDatum

end KLRAlgebra.ModuleCategorySanity
