import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Affine opens of a prestack with an initial point over a field

Such an open is empty or contains the initial point, and then its algebra is the algebra of that
point up to an invertible edge; over a field `k = π₀` the vanishing homotopy groups agree.

## Main results

* `DerivedGeometry.AffineOpens.identityPoint_initial_univ`;
* `DerivedGeometry.AffineOpens.empty_or_invertible`;
* `DerivedGeometry.AffineOpens.subsingleton_homotopyGroup_of_invertible`.
-/

namespace DerivedGeometry.AffineOpens

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat animatedAlgebras


variable {k : Type u} [CommRing k]

/-- An extension of a simplex of a full subcomplex from its boundary lies in it. -/
theorem exists_extension_of_mem {X : SSet.{u}} {P : Set (X _⦋0⦌)} {n : ℕ}
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u}))
    (τ : Δ[n + 1] ⟶ X) (hτ : ∂Δ[n + 1].ι ≫ τ = σ ≫ (InfinityCat.fullSubcomplex X P).ι) :
    ∃ τ' : Δ[n + 1] ⟶ (InfinityCat.fullSubcomplex X P : SSet.{u}), ∂Δ[n + 1].ι ≫ τ' = σ := by
  have hv : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ (∂Δ[n + 1]).obj (op ⦋0⦌) := fun v h =>
    absurd (Fintype.card_le_of_surjective _ h) (by simp)
  refine ⟨SSet.Subcomplex.lift τ (range_le_fullSubcomplex τ fun v => ?_), ?_⟩
  · rw [show τ.app _ v = ((σ.app _ ⟨v, hv v⟩) : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌).1 from
      congrArg (fun g : (∂Δ[n + 1] : SSet.{u}) ⟶ X => g.app _ ⟨v, hv v⟩) hτ]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨v, hv v⟩).2
  · rw [← cancel_mono (InfinityCat.fullSubcomplex X P).ι, Category.assoc]
    exact hτ

/-- All points of an affine form a Zariski open in which the identity point is initial. -/
theorem identityPoint_initial_univ (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ P : Set ((Prestack.Spec A).points _⦋0⦌),
      IsZariskiOpen (piZero k) (Prestack.Spec A).proj P ∧
      ∃ h : Prestack.Spec.identityPoint A ∈ (InfinityCat.fullSubcomplex (Prestack.Spec A).points P).obj (op ⦋0⦌),
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex (Prestack.Spec A).points P : SSet.{u + 1})) ⟨_, h⟩ := by
  refine ⟨Set.univ, fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
    fun _ => trivial, fun n σ hσ => ?_⟩
  have := animatedAlgebras.quasicategory k
  have hid : IsStronglyInitial (Prestack.Spec.identityPoint A) :=
    HomInitial.isStronglyInitial_identity A
  obtain ⟨τ, hτ⟩ := hid n (σ ≫ (InfinityCat.fullSubcomplex (Prestack.Spec A).points Set.univ).ι) (congrArg Subtype.val hσ)
  exact exists_extension_of_mem σ τ hτ

/-- In a prestack with an initial point over a field, an affine open is empty or the whole. -/
theorem empty_or_invertible {Y : Prestack k} {x y : Y.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hF : IsField ((piZeroChain (Y.proj.app _ x)).obj (0 : Fin 1)))
    {P : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (piZero k) Y.proj P)
    (hyP : y ∈ (InfinityCat.fullSubcomplex Y.points P).obj (op ⦋0⦌))
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1})) ⟨y, hyP⟩) :
    Subsingleton ((piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1)) ∨
      ∃ e : Edge (Y.proj.app _ x) (Y.proj.app _ y), IsInvertibleEdge e := by
  obtain ⟨W, hW⟩ := hP x
  obtain ⟨a⟩ := hx.nonempty_edge y
  rcases isEmpty_or_nonempty (PrimeSpectrum (pointRing (piZero k) Y.proj y)) with h | ⟨⟨p⟩⟩
  · exact Or.inl (PrimeSpectrum.isEmpty_iff_subsingleton.1 h)
  right
  have hq := (hW y a).1 ((vertex_mem_fullSubcomplex_iff _).1 hyP) ⟨p, rfl⟩
  have hsub : Subsingleton (PrimeSpectrum (pointRing (piZero k) Y.proj x)) :=
    let := hF.toField
    inferInstanceAs (Subsingleton (PrimeSpectrum ((piZeroChain (Y.proj.app _ x)).obj (0 : Fin 1))))
  have hxP : x ∈ P := (hW x (Edge.id x)).2 fun q _ => hsub.elim _ q ▸ hq
  let x₀ : (InfinityCat.fullSubcomplex Y.points P : SSet) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  have hx₀ : IsStronglyInitial x₀ := fun n σ hσ => by
    obtain ⟨τ, hτ⟩ := hx n (σ ≫ (InfinityCat.fullSubcomplex Y.points P).ι) (congrArg Subtype.val hσ)
    exact exists_extension_of_mem σ τ hτ
  obtain ⟨b⟩ := hx₀.nonempty_edge ⟨y, hyP⟩
  exact ⟨b.map ((InfinityCat.fullSubcomplex Y.points P).ι ≫ Y.proj), (hx₀.isInvertibleEdge hinit b).map _⟩

/-- Where a homotopy group vanishes, evaluation at the base point is injective. -/
theorem injective_evaluation {v : (animatedAlgebras k) _⦋0⦌} {n : ℕ}
    (h : Subsingleton (homotopyGroup n v (0 : Fin 1))) :
    Function.Injective ((sphereEvaluation n v).app (0 : Fin 1)).hom :=
  (injective_iff_map_eq_zero _).2 fun c hc => congrArg Subtype.val (@Subsingleton.elim _ h
    (⟨c, RingHom.mem_ker.2 hc⟩ : homotopyGroup n v (0 : Fin 1)) 0)

/-- Along an invertible edge the classes of spheres of the source map onto those of the target. -/
theorem sphereClasses_surjective {v w : (animatedAlgebras k) _⦋0⦌} (e : Edge v w)
    (he : IsInvertibleEdge e) (n : ℕ) :
    ∃ φ : (sphereClasses n v).obj (0 : Fin 1) →ₐ[k] (sphereClasses n w).obj (0 : Fin 1),
      Function.Surjective φ := by
  let g := nerve.homEquiv (e.map (invariantAlgebra
    (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))))
  have : IsIso g := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map _)
  exact ⟨g.hom, (ConcreteCategory.bijective_of_isIso g).2⟩

/-- Let `k` be a field and `π₀ v = k`.  If `w` is `v` up to an invertible edge, a homotopy group
that vanishes for `v` vanishes for `w`. -/
theorem subsingleton_homotopyGroup_of_invertible {k : Type u} [Field k]
    {v w : (animatedAlgebras k) _⦋0⦌} (e : Edge v w) (he : IsInvertibleEdge e)
    (hv : Function.Surjective (algebraMap k ((piZeroChain v).obj (0 : Fin 1)))) {n : ℕ}
    (hn : Subsingleton (homotopyGroup n v (0 : Fin 1))) :
    Subsingleton (homotopyGroup n w (0 : Fin 1)) := by
  rcases subsingleton_or_nontrivial ((piZeroChain w).obj (0 : Fin 1)) with h | h
  · exact Module.subsingleton ((piZeroChain w).obj (0 : Fin 1)) _
  obtain ⟨φ, hφ⟩ := sphereClasses_surjective e he n
  refine subsingleton_of_forall_eq 0 fun c => Subtype.ext ?_
  obtain ⟨z, hz⟩ := hφ c.1
  obtain ⟨q, hq⟩ := hv (((sphereEvaluation n v).app (0 : Fin 1)).hom z)
  obtain rfl : algebraMap k _ q = z :=
    injective_evaluation hn ((AlgHom.commutes _ q).trans hq)
  rw [φ.commutes] at hz
  have h0 := RingHom.mem_ker.1 c.2
  rw [← hz, AlgHom.commutes] at h0
  rw [← hz, (algebraMap k ((piZeroChain w).obj (0 : Fin 1))).injective
    (h0.trans (map_zero _).symm), map_zero]
  rfl

end DerivedGeometry.AffineOpens
