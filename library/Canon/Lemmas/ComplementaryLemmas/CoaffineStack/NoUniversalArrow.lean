import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.ConnectiveUniversal
import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.ShearExtensions
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.MapSpaceConjugation
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Algebras without a universal arrow to the connective ones

Let `A` be an algebra with nonnegative weights, and let `T` be a complex whose homology is bounded
below and lives in some negative degree.  If the shear of `A` has a map to `k ⊕ T` and `T` is a
retract of the shear in this way, then no arrow from the shear to a connective algebra is universal:
all maps to `k ⊕ T` would factor through it, so that `T` would be a retract of a connective complex.

## Main results

* `ComplementaryLemmas.CoaffineStack.not_isUniversalArrow`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry LanglandsSpectral

namespace ComplementaryLemmas.CoaffineStack

/-- If an arrow of a retraction factors through an object, there is a retraction from that object,
in the homotopy category. -/
theorem nonempty_retract_of_factorisation {M : SSet.{u}} [Quasicategory M]
    {x a z a' z' y : M _⦋0⦌} {p : Edge x a} {q : Edge a z} {r : Edge z x} {g : Edge x z}
    (h₁ : Edge.CompStruct p q g) (h₂ : Edge.CompStruct g r (Edge.id x)) {q' : Edge a' z'}
    (hq : q'.edge = q.edge) {e : Edge a' y} {t : Edge y z'} (h₃ : Edge.CompStruct e t q') :
    Nonempty (Retract (hoObj x) (hoObj y)) := by
  obtain rfl : a' = a := q'.src_eq.symm.trans ((congrArg (M.δ 1) hq).trans q.src_eq)
  obtain rfl : z' = z := q'.tgt_eq.symm.trans ((congrArg (M.δ 0) hq).trans q.tgt_eq)
  obtain rfl : q' = q := Edge.ext hq
  have key : ∀ {H : Type u} [Category.{u} H] {x a z y : H} {p : x ⟶ a} {e : a ⟶ y} {t : y ⟶ z}
      {r : z ⟶ x} {q : a ⟶ z} {g : x ⟶ z}, e ≫ t = q → p ≫ q = g → g ≫ r = 𝟙 x →
        (p ≫ e) ≫ t ≫ r = 𝟙 x := by
    rintro H _ x a z y p e t r _ _ rfl rfl h
    simpa only [Category.assoc] using h
  exact ⟨⟨_, _, key ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₃⟩)
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩)
    (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩).trans
      (Truncated.HomotopyCategory.homMk_id _))⟩⟩

variable {k : Type u} [Field k] [CharZero k] {A : WeightedAlgebra k}
  {T : SemifreeModule (groundAlgebra k).obj} {f : A.carrier →ₐ[k] TrivSqZeroExt k (T.basis →₀ k)}

/-- **A shear with a map to a coconnective extension has no universal arrow** to the connective
algebras, if the complex of the extension is a retract of the shear. -/
theorem not_isUniversalArrow (hf : IsCycleMap f) {σ : T.toDGModule ⟶ A.complex.toDGModule}
    (hσ : σ ≫ shearHom hf ≫ projectionMap T = 𝟙 _) {n : ℕ}
    (hT : ∀ i < -(n : ℤ), T.toDGModule.HomologyVanishes i) {i : ℤ} (hi : i < 0)
    (hTi : ¬ T.toDGModule.HomologyVanishes i)
    {b : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge ((WeightedAlgebra.shear k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((connectiveAlgebrasMap k).app _ b)) : ¬ IsUniversalArrow (connectiveAlgebrasMap k) e := by
  intro he
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (vectProj k)) := quasicategory_commutativeAlgebras
  have hloc := isLocalObject_of_isUniversalArrow he hT
  obtain ⟨m, hm⟩ := (isLocalObject_iff_bijective.1 hloc Δ[0]).2 (constCls Δ[0] (shearEdge hf))
  obtain ⟨t, rfl⟩ := MappingClass.exists_constCls_eq m
  obtain ⟨c⟩ := MapSpace.nonempty_compStruct_of_constCls_eq hm
  have : Quasicategory (moduleCategory (groundSemifree k)) := quasicategory_moduleCategory _
  let Q := SatakeTheory.semifreeModule (groundSemifree k)
  let T' : SemifreeModuleCat (groundAlgebra k).obj := T
  let A' : SemifreeModuleCat (groundAlgebra k).obj := A.complex
  let E' : SemifreeModuleCat (groundAlgebra k).obj := extension T
  let s : T' ⟶ A' := InducedCategory.homMk σ
  let g : A' ⟶ E' := shearArrow hf
  let p : E' ⟶ T' := InducedCategory.homMk (projectionMap T)
  obtain ⟨c₁⟩ := (nerve.nonempty_compStruct_iff s g (s ≫ g)).2 rfl
  obtain ⟨c₂⟩ := (nerve.nonempty_compStruct_iff (s ≫ g) p (𝟙 T')).2 (InducedCategory.hom_ext hσ)
  have hid : (nerve.edgeMk (𝟙 T')).map Q = Edge.id (Q.app (op ⦋0⦌) (nerveEquiv.symm T')) :=
    (congrArg (Edge.map · Q) (nerve.edgeMk_id T')).trans (Edge.map_id _ _)
  obtain ⟨r⟩ := nonempty_retract_of_factorisation (c₁.map Q) (hid ▸ c₂.map Q)
    (q' := (shearEdge hf).map (commutativeAlgebraForget (vectProj k))) (map_forget_shearEdge hf)
    (c.map (commutativeAlgebraForget (vectProj k)))
  exact hTi (forall_tupleOf_of_retract r (fun M => M.HomologyVanishes i)
    (fun g h hgh hN => hN.of_maps g h hgh) (fun a => forget_mem_connectiveTuples b a i hi)
    (0 : Fin 1))

end ComplementaryLemmas.CoaffineStack
