/-
The character stack of a topological space as the moduli stack of its local systems.
-/
import Canon.CharacterStack.Basic
import Canon.Lemmas.Links2.AffineTorsor
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Local systems and the character stack

Let `G = Spec H` be an affine group scheme over a field `k`.  A `G`-local system on a topological
space `X` over a commutative `k`-algebra `R` is a functor from the fundamental groupoid of `X` to
the groupoid of `G`-torsors over `Spec R`: a torsor at every point, with parallel transport along
the homotopy classes of paths.  The stack of these local systems is the character stack of `X`.

## Main definitions

* `AffineGroup.TorsorCat k H R`: the groupoid of `G`-torsors over `Spec R`.
* `CharacterStack.localSystems k H X`: the stack of `G`-local systems on `X`.
* `CharacterStack.monodromy k H X`: the functor that sends a local system to its torsors at the base
  points with the monodromy around the loops.

## Main result

* `CharacterStack.isEquivalence_monodromy`: the monodromy is an equivalence from the stack of
  local systems to the character stack.
-/

open CategoryTheory

open scoped TensorProduct

universe u w

noncomputable section

namespace AffineGroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {T : Type u} [CommRing T] [Algebra k T]

variable (k H R) in
/-- The `G`-torsors over `Spec R`, for `G = Spec H`, as the objects of a category. -/
structure TorsorCat where
  /-- The torsor. -/
  torsor : Torsor k H R

namespace TorsorCat

/-- A map of torsors `P → Q` over `Spec R`: a `G`-equivariant map over `Spec R`, given by the map
from the functions on `Q` to the functions on `P`. -/
@[ext]
structure Hom (P Q : TorsorCat k H R) where
  /-- The map of functions. -/
  pullback : Q.torsor.carrier →ₐ[k] P.torsor.carrier
  /-- It is a map of torsors over the identity of `R`. -/
  isHom : Torsor.IsHom (AlgHom.id k R) Q.torsor P.torsor pullback

instance instCategory : Category (TorsorCat k H R) where
  Hom := Hom
  id P := ⟨AlgHom.id k _, Torsor.IsHom.id _⟩
  comp φ ψ := ⟨φ.pullback.comp ψ.pullback, ψ.isHom.comp φ.isHom⟩

@[ext]
theorem hom_ext {P Q : TorsorCat k H R} {φ ψ : P ⟶ Q} (h : φ.pullback = ψ.pullback) : φ = ψ :=
  Hom.ext h

@[simp]
theorem pullback_id (P : TorsorCat k H R) : Hom.pullback (𝟙 P) = AlgHom.id k _ :=
  rfl

@[simp]
theorem pullback_comp {P Q P' : TorsorCat k H R} (φ : P ⟶ Q) (ψ : Q ⟶ P') :
    (φ ≫ ψ).pullback = φ.pullback.comp ψ.pullback :=
  rfl

end TorsorCat

namespace Torsor

variable {P : Torsor k H R} {Q : Torsor k H S}

/-- The translate of a point of `P` by a point of the group, after a map of algebras. -/
theorem comp_act (p : P.carrier →ₐ[k] T) {T' : Type u} [CommRing T'] [Algebra k T'] (f : T →ₐ[k] T')
    (g : Points k H T) : f.comp (P.act p g) = P.act (f.comp p) (Points.map f g) := by
  have h : f.comp (Algebra.TensorProduct.lift p g.hom fun _ _ => Commute.all _ _) =
      Algebra.TensorProduct.lift (f.comp p) (Points.map f g).hom fun _ _ => Commute.all _ _ := by
    ext x <;> simp
  simp only [act, ← AlgHom.comp_assoc, h]

/-- A map of torsors `Q → P` commutes with the translations by points of the group. -/
theorem IsHom.act_comp {f : R →ₐ[k] S} {φ : P.carrier →ₐ[k] Q.carrier} (hφ : IsHom f P Q φ)
    (q : Q.carrier →ₐ[k] T) (g : Points k H T) : (Q.act q g).comp φ = P.act (q.comp φ) g := by
  have h : (Algebra.TensorProduct.lift q g.hom fun _ _ => Commute.all _ _).comp
      (Algebra.TensorProduct.map φ (AlgHom.id k H)) =
      Algebra.TensorProduct.lift (q.comp φ) g.hom fun _ _ => Commute.all _ _ := by
    ext x <;> simp
  ext b
  exact (congrArg _ (hφ.2 b)).trans (DFunLike.congr_fun h (P.coact b))

/-- Two points of a torsor over the same point of the base differ by a point of the group. -/
theorem exists_act_eq (p q : P.carrier →ₐ[k] T) (h : ∀ r : R, p (P.str r) = q (P.str r)) :
    ∃ g : Points k H T, P.act p g = q := by
  let ψ : P.carrier ⊗[k] P.carrier →ₐ[k] T :=
    Algebra.TensorProduct.lift p q fun _ _ => Commute.all _ _
  have hψ : ∀ x ∈ RingHom.ker (canonicalMap P.coact), ψ x = 0 := by
    intro x hx
    rw [P.ker_canonicalMap] at hx
    refine (Ideal.span_le (I := RingHom.ker ψ)).2 ?_ hx
    rintro _ ⟨r, rfl⟩
    simp [RingHom.mem_ker, ψ, h r]
  let φ : P.carrier ⊗[k] H →ₐ[k] T := (Ideal.Quotient.liftₐ _ ψ hψ).comp
    (Ideal.quotientKerAlgEquivOfSurjective P.canonicalMap_surjective).symm.toAlgHom
  have hφ : φ.comp (canonicalMap P.coact) = ψ := by
    refine AlgHom.ext fun x => ?_
    have e : (Ideal.quotientKerAlgEquivOfSurjective P.canonicalMap_surjective).symm
        (canonicalMap P.coact x) = Ideal.Quotient.mk _ x :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    exact congrArg (Ideal.Quotient.liftₐ _ ψ hψ) e
  exact ⟨_, (Published2.AffineTorsor.act_eq_iff_of_comp hφ _).2 rfl⟩

/-- Translating a point by the universal point of the group is the coaction. -/
theorem act_includeLeft_of_includeRight (P : Torsor k H R) :
    P.act (Algebra.TensorProduct.includeLeft : P.carrier →ₐ[k] P.carrier ⊗[k] H)
      (.of Algebra.TensorProduct.includeRight) = P.coact := by
  have h : (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      (Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] P.carrier ⊗[k] H)).hom
      fun _ _ => Commute.all _ _) = AlgHom.id k (P.carrier ⊗[k] H) := by
    ext x <;> simp
  rw [act, h, AlgHom.id_comp]

end Torsor

namespace TorsorCat

open Published2.AffineTorsor CharacterStack

variable {P : TorsorCat k H R} {Q : TorsorCat k H S}

/-- The **displacement** of a map `φ : P → P` of torsors: the map `g` from `P` to the group with
`φ p = p g(p)`, as a point of the group with values in the functions on `P`. -/
def displacement (φ : End P) : Points k H P.torsor.carrier :=
  (P.torsor.exists_act_eq (AlgHom.id k _) (Hom.pullback φ) fun r => (φ.isHom.1 r).symm).choose

theorem act_displacement (φ : End P) :
    P.torsor.act (AlgHom.id k _) (displacement φ) = Hom.pullback φ :=
  (P.torsor.exists_act_eq (AlgHom.id k _) (Hom.pullback φ)
    fun r => (φ.isHom.1 r).symm).choose_spec

/-- The displacement is a homomorphism from the maps of a torsor to itself. -/
def displacementHom (P : TorsorCat k H R) : End P →* Points k H P.torsor.carrier where
  toFun := displacement
  map_one' := act_injective (AlgHom.id k _) <| (act_displacement _).trans (act_one _).symm
  map_mul' φ ψ := act_injective (AlgHom.id k _) <| by
    rw [act_displacement, act_mul, act_displacement φ]
    change (Hom.pullback ψ).comp (Hom.pullback φ) = _
    rw [← act_displacement ψ, φ.isHom.act_comp, AlgHom.id_comp]

/-- Maps of torsors are equal when they have the same displacement. -/
theorem displacementHom_injective (P : TorsorCat k H R) :
    Function.Injective (displacementHom P) := fun φ ψ h => by
  refine hom_ext ?_
  rw [← act_displacement φ, ← act_displacement ψ]
  exact congrArg _ h

/-- The displacement `g` of a map of torsors satisfies `g(p h) = h⁻¹ g(p) h`. -/
theorem isConjEquivariant_displacementHom {Γ : Type w} [Group Γ] (ρ : Γ →* End P) :
    IsConjEquivariant P.torsor ((displacementHom P).comp ρ) := by
  intro γ
  refine act_injective P.torsor.coact ?_
  have h : P.torsor.act P.torsor.coact (Points.map P.torsor.coact (displacement (ρ γ))) =
      P.torsor.coact.comp (Hom.pullback (ρ γ)) := by
    rw [← act_displacement, Torsor.comp_act, AlgHom.comp_id]
  refine h.trans ?_
  conv_rhs => rw [← P.torsor.act_includeLeft_of_includeRight]
  rw [← act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, act_mul]
  have h' : P.torsor.act Algebra.TensorProduct.includeLeft
      (Points.map Algebra.TensorProduct.includeLeft (displacement (ρ γ))) =
      (Algebra.TensorProduct.includeLeft : _ →ₐ[k] P.torsor.carrier ⊗[k] H).comp
        (Hom.pullback (ρ γ)) := by
    rw [← act_displacement, Torsor.comp_act, AlgHom.comp_id]
  refine Eq.trans ?_ (congrArg (P.torsor.act · _) h').symm
  rw [← (ρ γ).isHom.act_comp, P.torsor.act_includeLeft_of_includeRight]

/-- A homomorphism to the maps from a torsor to the group that is equivariant for the conjugation
is the displacement of a homomorphism to the maps of the torsor to itself. -/
theorem exists_displacementHom_comp_eq {Γ : Type w} [Group Γ] (P : TorsorCat k H R)
    (ρ : Γ →* Points k H P.torsor.carrier) (hρ : IsConjEquivariant P.torsor ρ) :
    ∃ σ : Γ →* End P, (displacementHom P).comp σ = ρ := by
  have key : ∀ γ, ∃ φ : End P, displacementHom P φ = ρ γ := by
    intro γ
    refine ⟨⟨P.torsor.act (AlgHom.id k _) (ρ γ), fun r => ?_, fun b => ?_⟩,
      act_injective (AlgHom.id k _) (act_displacement _)⟩
    · exact DFunLike.congr_fun (act_comp_str (P := P.torsor) (AlgHom.id k _) (ρ γ)) r
    · refine (DFunLike.congr_fun
        (P.torsor.comp_act (AlgHom.id k _) P.torsor.coact (ρ γ)) b).trans ?_
      rw [hρ γ, AlgHom.comp_id]
      conv_lhs => enter [1, 2]; rw [← P.torsor.act_includeLeft_of_includeRight]
      rw [← act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, act_mul]
      have h := P.torsor.comp_act (AlgHom.id k _)
        (Algebra.TensorProduct.includeLeft : _ →ₐ[k] P.torsor.carrier ⊗[k] H) (ρ γ)
      rw [AlgHom.comp_id] at h
      rw [← h, Torsor.act, AlgHom.comp_apply]
      congr 1
      ext x <;> simp
  choose σ hσ using key
  refine ⟨⟨⟨σ, ?_⟩, fun γ γ' => ?_⟩, MonoidHom.ext hσ⟩
  · exact displacementHom_injective P (by rw [hσ, map_one, map_one])
  · exact displacementHom_injective P (by rw [map_mul, hσ, hσ, hσ, map_mul])

/-- A map of torsors over a map of the bases commutes with two maps of the torsors to themselves
exactly when it carries the displacement of one to that of the other. -/
theorem comp_pullback_eq_iff {f : R →ₐ[k] S} {φ : P.torsor.carrier →ₐ[k] Q.torsor.carrier}
    (hφ : Torsor.IsHom f P.torsor Q.torsor φ) (α : End P) (β : End Q) :
    φ.comp (Hom.pullback α) = (Hom.pullback β).comp φ ↔
      Points.map φ (displacementHom P α) = displacementHom Q β := by
  have h₁ : φ.comp (Hom.pullback α) = P.torsor.act φ (Points.map φ (displacementHom P α)) := by
    rw [← act_displacement α, Torsor.comp_act, AlgHom.comp_id]
    rfl
  have h₂ : (Hom.pullback β).comp φ = P.torsor.act φ (displacementHom Q β) := by
    rw [← act_displacement β, hφ.act_comp, AlgHom.id_comp]
    rfl
  rw [h₁, h₂, (act_injective φ).eq_iff]

end TorsorCat

end AffineGroup

namespace CharacterStack

open AffineGroup

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (X : Type w) [TopologicalSpace X]

/-- A **`G`-local system** on the topological space `X` over the commutative `k`-algebra `R`, for
`G = Spec H`: a functor from the fundamental groupoid of `X` to the groupoid of `G`-torsors over
`Spec R`, that is, a torsor at every point of `X` with parallel transport along the homotopy classes
of paths. -/
abbrev LocalSystem (R : Type u) [CommRing R] [Algebra k R] : Type (max (u + 1) w) :=
  FundamentalGroupoid X ⥤ TorsorCat k H R

/-- The `G`-local systems on `X` over all commutative `k`-algebras. -/
structure LocalSystems where
  /-- The algebra over which the local system is given. -/
  algebra : CommAlgCat.{u} k
  /-- The local system. -/
  localSystem : LocalSystem k H X algebra

variable {k H X}

/-- A morphism of local systems over a map of the base algebras: a map of torsors over it at every
point of `X`, compatible with the parallel transport. -/
@[ext]
structure LocalSystems.Hom (x y : LocalSystems k H X) where
  /-- The map of the base algebras. -/
  base : x.1 ⟶ y.1
  /-- The maps of the torsors. -/
  app (a : FundamentalGroupoid X) : (x.2.obj a).torsor.carrier →ₐ[k] (y.2.obj a).torsor.carrier
  isHom (a : FundamentalGroupoid X) :
    Torsor.IsHom base.hom (x.2.obj a).torsor (y.2.obj a).torsor (app a)
  natural {a b : FundamentalGroupoid X} (γ : a ⟶ b) :
    (app a).comp (x.2.map γ).pullback = (y.2.map γ).pullback.comp (app b)

instance LocalSystems.instCategory : Category (LocalSystems k H X) where
  Hom := LocalSystems.Hom
  id x := ⟨𝟙 x.1, fun _ => AlgHom.id k _, fun _ => Torsor.IsHom.id _, fun _ => rfl⟩
  comp φ ψ := ⟨φ.base ≫ ψ.base, fun a => (ψ.app a).comp (φ.app a),
    fun a => (φ.isHom a).comp (ψ.isHom a), fun γ => by
      rw [AlgHom.comp_assoc, φ.natural, ← AlgHom.comp_assoc, ψ.natural, AlgHom.comp_assoc]⟩

variable (k H X)

/-- The stack of `G`-local systems on `X`, as a category over the commutative `k`-algebras. -/
def localSystems : BasedCategory.{max u w, max (u + 1) w} (CommAlgCat.{u} k) where
  obj := LocalSystems k H X
  p :=
    { obj := fun x => x.1
      map := fun {x y} (φ : LocalSystems.Hom x y) => φ.base
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- The monodromy of a local system at the point `a`, with its torsor. -/
def monodromyAt (x : LocalSystems k H X) (a : X) :
    HomQuotientPoint k H (FundamentalGroup X a) x.1 :=
  ⟨⟨(x.2.obj ⟨a⟩).torsor, (TorsorCat.displacementHom _).comp (x.2.mapEnd ⟨a⟩)⟩,
    TorsorCat.isConjEquivariant_displacementHom _⟩

/-- The **monodromy** of local systems: the functor over the commutative `k`-algebras from the stack
of `G`-local systems on `X` to the character stack of `X` that sends a local system to its torsors
at the base points of the path components, each with the homomorphism from the fundamental group by
which the parallel transport along the loops moves the points of the torsor. -/
def monodromy : localSystems k H X ⥤ᵇ CharacterStack k H X where
  obj x := ⟨x.1, fun c => monodromyAt k H X x c.out⟩
  map {x y} (φ : LocalSystems.Hom x y) :=
    ⟨(φ.base, fun c => φ.app ⟨c.out⟩), fun _ => ⟨φ.isHom _, fun _ =>
      (TorsorCat.comp_pullback_eq_iff (φ.isHom _) _ _).1 (φ.natural _)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable {X}

/-- Every point is joined to the base point of its path component. -/
theorem nonempty_hom_out (a : FundamentalGroupoid X) :
    Nonempty ((⟨(ZerothHomotopy.mk a.as).out⟩ : FundamentalGroupoid X) ⟶ a) :=
  Nonempty.map (fun p => ⟦p⟧) (Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk a.as)))

/-- Base points that are joined belong to the same path component. -/
theorem eq_of_hom_out {c c' : ZerothHomotopy X}
    (γ : (⟨c.out⟩ : FundamentalGroupoid X) ⟶ ⟨c'.out⟩) : c = c' := by
  induction γ using Quotient.inductionOn with
  | h p => exact Quotient.out_equiv_out.1 ⟨p⟩

variable {k H}

theorem LocalSystems.pullback_inv_comp (x : LocalSystems k H X) {a b : FundamentalGroupoid X}
    (γ : a ⟶ b) : (x.2.map (Groupoid.inv γ)).pullback.comp (x.2.map γ).pullback =
      AlgHom.id k _ := by
  rw [← TorsorCat.pullback_comp, ← Functor.map_comp, Groupoid.inv_comp,
    CategoryTheory.Functor.map_id]
  rfl

/-- A morphism of local systems is determined at a point by its value at a joined point. -/
theorem LocalSystems.Hom.app_eq {x y : LocalSystems k H X} (φ : LocalSystems.Hom x y)
    {a b : FundamentalGroupoid X} (γ : b ⟶ a) : φ.app a =
      (y.2.map (Groupoid.inv γ)).pullback.comp ((φ.app b).comp (x.2.map γ).pullback) := by
  rw [φ.natural, ← AlgHom.comp_assoc, y.pullback_inv_comp, AlgHom.id_comp]

variable (k H X)

theorem faithful_monodromy : (monodromy k H X).toFunctor.Faithful :=
  ⟨fun {x y} (φ ψ : LocalSystems.Hom x y) h => by
    have h₁ : φ.base = ψ.base := congrArg (fun χ => χ.1.1) h
    have h₂ : ∀ c : ZerothHomotopy X, φ.app ⟨c.out⟩ = ψ.app ⟨c.out⟩ :=
      congrFun (congrArg (fun χ => χ.1.2) h)
    refine LocalSystems.Hom.ext h₁ (funext fun a => ?_)
    obtain ⟨γ⟩ := nonempty_hom_out a
    rw [φ.app_eq γ, ψ.app_eq γ, h₂]⟩

variable {k H X}

/-- Maps of the torsors at the base points that are compatible with the monodromy are compatible
with the parallel transport between the base points. -/
theorem comp_map_eq {x y : LocalSystems k H X} {f : x.1 ⟶ y.1}
    {ψ : ∀ c : ZerothHomotopy X,
      (x.2.obj ⟨c.out⟩).torsor.carrier →ₐ[k] (y.2.obj ⟨c.out⟩).torsor.carrier}
    (h : ∀ c : ZerothHomotopy X, HomQuotientPoint.IsHom f.hom (monodromyAt k H X x c.out)
      (monodromyAt k H X y c.out) (ψ c)) {c c' : ZerothHomotopy X}
    (γ : (⟨c.out⟩ : FundamentalGroupoid X) ⟶ ⟨c'.out⟩) :
    (ψ c).comp (x.2.map γ).pullback = (y.2.map γ).pullback.comp (ψ c') := by
  obtain rfl := eq_of_hom_out γ
  exact (TorsorCat.comp_pullback_eq_iff (h c).1 (x.2.map γ) (y.2.map γ)).2 ((h c).2 γ)

/-- Maps of the torsors at the base points that are compatible with the monodromy extend to a
morphism of local systems. -/
theorem exists_hom_of_isHom {x y : LocalSystems k H X} {f : x.1 ⟶ y.1}
    {ψ : ∀ c : ZerothHomotopy X,
      (x.2.obj ⟨c.out⟩).torsor.carrier →ₐ[k] (y.2.obj ⟨c.out⟩).torsor.carrier}
    (h : ∀ c : ZerothHomotopy X, HomQuotientPoint.IsHom f.hom (monodromyAt k H X x c.out)
      (monodromyAt k H X y c.out) (ψ c)) :
    ∃ φ : LocalSystems.Hom x y, φ.base = f ∧ ∀ c : ZerothHomotopy X, φ.app ⟨c.out⟩ = ψ c := by
  obtain ⟨γ⟩ : Nonempty (∀ a : FundamentalGroupoid X,
      (⟨(ZerothHomotopy.mk a.as).out⟩ : FundamentalGroupoid X) ⟶ a) :=
    ⟨fun a => (nonempty_hom_out a).some⟩
  refine ⟨⟨f, fun a => (y.2.map (Groupoid.inv (γ a))).pullback.comp
    ((ψ (ZerothHomotopy.mk a.as)).comp (x.2.map (γ a)).pullback), fun a => ?_, fun {a b} δ => ?_⟩,
    rfl, fun c => ?_⟩
  · exact ((x.2.map (γ a)).isHom.comp (h _).1).comp (y.2.map (Groupoid.inv (γ a))).isHom
  · have e : γ a ≫ δ = (γ a ≫ δ ≫ Groupoid.inv (γ b)) ≫ γ b := by simp
    have e' : Groupoid.inv (γ a) ≫ γ a ≫ δ ≫ Groupoid.inv (γ b) = δ ≫ Groupoid.inv (γ b) := by
      simp
    calc _ = (y.2.map (Groupoid.inv (γ a))).pullback.comp
          ((ψ (ZerothHomotopy.mk a.as)).comp (x.2.map (γ a ≫ δ)).pullback) := by
          rw [Functor.map_comp, TorsorCat.pullback_comp, AlgHom.comp_assoc, AlgHom.comp_assoc]
      _ = (y.2.map (Groupoid.inv (γ a) ≫ γ a ≫ δ ≫ Groupoid.inv (γ b))).pullback.comp
          ((ψ (ZerothHomotopy.mk b.as)).comp (x.2.map (γ b)).pullback) := by
          rw [e, Functor.map_comp, TorsorCat.pullback_comp, ← AlgHom.comp_assoc (ψ _),
            comp_map_eq h, Functor.map_comp y.2 (Groupoid.inv (γ a)), TorsorCat.pullback_comp]
          simp only [AlgHom.comp_assoc]
      _ = _ := by rw [e', Functor.map_comp, TorsorCat.pullback_comp, AlgHom.comp_assoc]
  · refine (congrArg (AlgHom.comp (y.2.map (Groupoid.inv (γ ⟨c.out⟩))).pullback)
      (comp_map_eq h (γ ⟨c.out⟩))).trans ?_
    rw [← AlgHom.comp_assoc, y.pullback_inv_comp, AlgHom.id_comp]

variable (k H X)

theorem full_monodromy : (monodromy k H X).toFunctor.Full :=
  ⟨fun {_ _} χ => by
    obtain ⟨φ, h₁, h₂⟩ := exists_hom_of_isHom χ.2
    exact ⟨φ, Subtype.ext (Prod.ext h₁ (funext h₂))⟩⟩

/-- The loops at the base points of the path components, as a part of the fundamental groupoid. -/
def baseLoops : (Σ c : ZerothHomotopy X, SingleObj (FundamentalGroup X c.out)) ⥤
    FundamentalGroupoid X :=
  Sigma.desc fun c => SingleObj.functor (MonoidHom.id (FundamentalGroup X c.out))

instance isEquivalence_baseLoops : (baseLoops X).IsEquivalence where
  faithful := ⟨fun {a b} f g h => by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    exact congrArg _ h⟩
  full := ⟨fun {a b} γ => by
    obtain ⟨c, _⟩ := a
    obtain ⟨c', _⟩ := b
    obtain rfl := eq_of_hom_out γ
    exact ⟨.mk γ, rfl⟩⟩
  essSurj := ⟨fun a => ⟨⟨ZerothHomotopy.mk a.as, .star _⟩,
    (nonempty_hom_out a).map fun γ => (Groupoid.isoEquivHom _ _).symm γ⟩⟩

theorem essSurj_monodromy : (monodromy k H X).toFunctor.EssSurj := by
  refine ⟨fun o => ?_⟩
  have hσ := fun c : ZerothHomotopy X =>
    TorsorCat.exists_displacementHom_comp_eq ⟨(o.2 c).torsor⟩ (o.2 c).rep (o.2 c).2
  choose σ hσ using hσ
  let D : (Σ c : ZerothHomotopy X, SingleObj (FundamentalGroup X c.out)) ⥤ TorsorCat k H o.1 :=
    Sigma.desc fun c => SingleObj.functor (σ c)
  let F : LocalSystem k H X o.1 := (baseLoops X).inv ⋙ D
  let η : baseLoops X ⋙ F ≅ D := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (baseLoops X).asEquivalence.unitIso.symm D ≪≫ D.leftUnitor
  let x : LocalSystems k H X := ⟨o.1, F⟩
  have hη : ∀ c : ZerothHomotopy X, ∀ γ : FundamentalGroup X c.out,
      Points.map (η.inv.app ⟨c, .star _⟩).pullback ((monodromyAt k H X x c.out).rep γ) =
        (o.2 c).rep γ := fun c γ => by
    refine ((TorsorCat.comp_pullback_eq_iff (η.inv.app ⟨c, .star _⟩).isHom (F.map γ) (σ c γ)).1
      (congrArg TorsorCat.Hom.pullback (η.inv.naturality (.mk γ)).symm)).trans ?_
    exact DFunLike.congr_fun (hσ c) γ
  have hη' : ∀ c : ZerothHomotopy X, ∀ γ : FundamentalGroup X c.out,
      Points.map (η.hom.app ⟨c, .star _⟩).pullback ((o.2 c).rep γ) =
        (monodromyAt k H X x c.out).rep γ := fun c γ => by
    refine (congrArg _ (DFunLike.congr_fun (hσ c) γ).symm).trans ?_
    exact (TorsorCat.comp_pullback_eq_iff (η.hom.app ⟨c, .star _⟩).isHom (σ c γ) (F.map γ)).1
      (congrArg TorsorCat.Hom.pullback (η.hom.naturality (.mk γ)).symm)
  exact ⟨x, ⟨{
    hom := ⟨(𝟙 o.1, fun c => (η.inv.app ⟨c, .star _⟩).pullback),
      fun c => ⟨(η.inv.app ⟨c, .star _⟩).isHom, hη c⟩⟩
    inv := ⟨(𝟙 o.1, fun c => (η.hom.app ⟨c, .star _⟩).pullback),
      fun c => ⟨(η.hom.app ⟨c, .star _⟩).isHom, hη' c⟩⟩
    hom_inv_id := Subtype.ext (Prod.ext rfl (funext fun c =>
      congrArg TorsorCat.Hom.pullback (η.hom_inv_id_app ⟨c, .star _⟩)))
    inv_hom_id := Subtype.ext (Prod.ext rfl (funext fun c =>
      congrArg TorsorCat.Hom.pullback (η.inv_hom_id_app ⟨c, .star _⟩))) }⟩⟩

/-- **The character stack is the moduli stack of local systems**: the monodromy is an equivalence of
categories over the commutative `k`-algebras from the stack of `G`-local systems on the topological
space `X` to the character stack of `X`. -/
theorem isEquivalence_monodromy : (monodromy k H X).toFunctor.IsEquivalence :=
  ⟨faithful_monodromy k H X, full_monodromy k H X, essSurj_monodromy k H X⟩

end CharacterStack
