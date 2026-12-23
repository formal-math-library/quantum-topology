import Canon.AltlandZirnbauer.BandInsulator
import Canon.KTheory.RealK
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Crystallographic symmetry and the ten classes of band insulators

Lattice symmetries realised by isometries of Euclidean space, symmorphic ones, products of a
lattice with a symmetry class, and the torus of momenta as a Real space.
-/

noncomputable section

open KTheory

namespace AltlandZirnbauer

/-- A crystallographic symmetry group: a lattice symmetry with an action on Euclidean space by
isometries whose kernel is finite and whose image is cocompact and discrete, as a subset of the maps
with the topology of pointwise convergence (`Subgroup.isDiscrete_isometries_iff`).  These are the
conditions on a discrete cocompact action in the usual topological terms, by
`AltlandZirnbauer.exists_crystallographicSymmetry_iff`.  Its translations act by the vectors of a
lattice of space: exactly the translations by elements with `φ = c = 1`, so all of them for a space
group (`AltlandZirnbauer.CrystallographicSymmetry.range_vector_eq_setOf`).  A translation by an
element with a sign may lie outside, as the half translation of an antiferromagnet does, which
reverses the magnetic moments and is antiunitary.

See more: Freed–Moore, Twisted equivariant matter, Definition 2.9
Convention: the lattice, part of the datum, may be a proper sublattice of the translations in the image (with basis), as magnetic groups need: those by elements on which φ and c are trivial, as they are on the lattice; symmorphic refers to it; discreteness of the image is finiteness of its elements moving the origin by at most a given distance, the same for subgroups of isometries.
-/
structure CrystallographicSymmetry (d : ℕ) where
  /-- The lattice symmetry. -/
  lattice : LatticeSymmetry d
  /-- The homomorphism to the isometries. -/
  isometry : lattice.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
  /-- Its kernel is finite. -/
  finite_ker : Finite isometry.ker
  /-- Its image is discrete. -/
  discrete_range : ∀ R : ℝ, {f ∈ Set.range isometry | dist (f 0) 0 ≤ R}.Finite
  /-- Its image is cocompact. -/
  cocompact_range : ∃ R : ℝ, ∀ x, ∃ g, dist x (isometry g 0) ≤ R
  /-- The vectors of the translations. -/
  vector : lattice.translations → EuclideanSpace ℝ (Fin d)
  /-- A translation adds its vector. -/
  isometry_translation : ∀ (n : lattice.translations) x, isometry n x = x + vector n
  /-- The vectors form a lattice: those of the basis are independent over `ℝ`. -/
  linearIndependent_vector : LinearIndependent ℝ fun j : Fin d =>
    vector (lattice.basis (Multiplicative.ofAdd (Pi.single j 1)))
  /-- The lattice holds every translation in the image by an element with `φ = c = 1`. -/
  exists_vector_eq : ∀ g v, (∀ x, isometry g x = x + v) →
    lattice.antiunitary g = 1 → lattice.hamiltonian g = 1 → ∃ n, vector n = v

namespace LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- The Brillouin torus with the involution `χ ↦ χ⁻¹`, as a Real space. It is the torus `ℝ^d/ℤ^d` of
momenta with the reversal `k ↦ -k` (`AltlandZirnbauer.LatticeSymmetry.exists_realTorus_homeomorph`).

See more: kitaev-periodic-table-topological p.14
-/
def realTorus : RealSpace where
  carrier := σ.Torus
  conj :=
    { toFun := fun χ =>
        { toFun := fun n => (χ n)⁻¹
          map_one' := by
            have h : χ (1 : σ.translations) = 1 :=
              MonoidHom.map_one (χ : σ.translations →* Circle)
            rw [h, inv_one]
          map_mul' := fun m n => by
            have h : χ (m * n) = χ m * χ n := MonoidHom.map_mul (χ : σ.translations →* Circle) m n
            rw [h, mul_inv] }
      continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun n =>
        (BrillouinTorus.eval n).continuous.inv }
  conj_conj χ := DFunLike.ext _ _ fun n => inv_inv (χ n)

/-- The symmetry is the product of the translations with the symmetries of the class `L`, with
`φ` and `c` those of the class, the extension pulled back from one of the class along the
projection and split over the translations by that pullback. For Kitaev's classes of Majorana modes
on a lattice the admissible Hamiltonians of such a symmetry are his translation-invariant gapped
ones, by `AltlandZirnbauer.exists_majorana_latticeSystem`, and Karoubi's group of the twisted
Brillouin torus is the group of phases of the class on it, by
`AltlandZirnbauer.LatticeSymmetry.nonempty_karoubiK_phases`.

See more: kitaev-periodic-table-topological p.14
-/
def IsProductWithClass (L : CartanLabel) : Prop :=
  ∃ (p : σ.sym →* L.symmetries) (q : σ.sym →* σ.translations),
    Function.Bijective (fun g => (q g, p g)) ∧
    (∀ n : σ.translations, q n = n ∧ p n = 1) ∧
    (∀ g, σ.antiunitary g = antiunitarySign (p g : KleinGroup)) ∧
    (∀ g, σ.hamiltonian g = hamiltonianSign (p g : KleinGroup)) ∧
    ∃ τ : TwistedExtension (restrictedSign L.symmetries), L.Describes L.symmetries τ ∧
      ∃ F : σ.extension.carrier →* τ.carrier,
        (∀ z, F (σ.extension.ext.inl z) = τ.ext.inl z) ∧
        (∀ e, τ.ext.rightHom (F e) = p (σ.extension.ext.rightHom e)) ∧
        ∀ n, F (σ.splitting n) = 1

/-- A symmorphic structure: the symmetry group is the semidirect product of the translations and
a point group, given by a projection and a section, and signs and extension are pulled back from
the point group. A lattice symmetry has one if and only if the translations have a complement, that
is, if its group is the semidirect product of them and a subgroup
(`AltlandZirnbauer.LatticeSymmetry.nonempty_symmorphic_iff`); the section is the only choice
(`AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_equiv`).

See more: Freed–Moore, Twisted equivariant matter, Section 10
-/
structure Symmorphic where
  /-- The point group. -/
  point : Type
  /-- Its group structure. -/
  [group : Group point]
  /-- The projection. -/
  proj : σ.sym →* point
  /-- The section. -/
  sec : point →* σ.sym
  /-- It is a section. -/
  proj_sec : ∀ g, proj (sec g) = g
  /-- The kernel of the projection consists of the translations. -/
  ker_proj : proj.ker = σ.translations
  /-- The sign `φ` of the point group. -/
  antiunitary : point →* ℤˣ
  /-- The sign `c` of the point group. -/
  hamiltonian : point →* ℤˣ
  /-- `φ` is pulled back. -/
  antiunitary_proj : ∀ g, σ.antiunitary g = antiunitary (proj g)
  /-- `c` is pulled back. -/
  hamiltonian_proj : ∀ g, σ.hamiltonian g = hamiltonian (proj g)
  /-- The extension of the point group. -/
  extension : TwistedExtension antiunitary
  /-- The morphism of extensions. -/
  map : σ.extension.carrier →* extension.carrier
  /-- It is the identity on the circle. -/
  map_inl : ∀ z, map (σ.extension.ext.inl z) = extension.ext.inl z
  /-- It lies over the projection. -/
  rightHom_map : ∀ e, extension.ext.rightHom (map e) = proj (σ.extension.ext.rightHom e)
  /-- It kills the lifted translations. -/
  map_splitting : ∀ n, map (σ.splitting n) = 1

instance (s : σ.Symmorphic) : Group s.point := s.group

/-- The twisting of the torus acted on by the point group of a symmorphic symmetry. Its K-group is
that of the lattice symmetry, by restriction of bundles along the section
(`AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_freedMooreK_addEquiv`).

See more: Freed–Moore, Twisted equivariant matter, Section 10
-/
def Symmorphic.twist {σ : LatticeSymmetry d} (s : σ.Symmorphic) : EquivariantTwist where
  space := σ.Torus
  sym := s.point
  antilinearSign := s.antiunitary
  paritySign := s.hamiltonian
  extension := s.extension
  act g := σ.momentumAct (s.sec g)
  act_one χ := by rw [map_one, σ.momentumAct_one]
  act_mul g h χ := by rw [map_mul, σ.momentumAct_mul]
  kernel := ⊥
  act_kernel n hn χ := by rw [Subgroup.mem_bot.1 hn, map_one, σ.momentumAct_one]
  lift := 1
  rightHom_lift n := by simp [Subgroup.mem_bot.1 n.2]
  scalar _ := ContinuousMap.const _ 1
  scalar_mul _ _ _ := (mul_one 1).symm
  normal := inferInstance
  antilinearSign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  paritySign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  conj_lift e n := by simp
  scalar_conj g n χ := by simp [signAct]

/-- The point group is finite. -/
instance {σ : LatticeSymmetry d} (s : σ.Symmorphic) : s.twist.kernel.FiniteIndex := by
  have : s.proj.ker.FiniteIndex := s.ker_proj ▸ σ.finiteIndex
  have : Finite s.point := .of_surjective (QuotientGroup.kerLift s.proj) fun g =>
    ⟨s.sec g, s.proj_sec g⟩
  exact inferInstanceAs (⊥ : Subgroup s.point).FiniteIndex

/-- The graded bundle `T'` for the point group is the restriction of the graded bundle `T` for
the lattice symmetry along the section: continuous fibrewise linear identifications with
continuous inverse that carry one gradation to the other and, for every element of the extension
over the section, the action of its image to the action of the element. The restrictions of `T` are
the copies of one bundle, `T` with the point group acting through the section
(`AltlandZirnbauer.LatticeSymmetry.Symmorphic.isRestriction_iff_iso_toPoint`), and restriction is an
isomorphism of K-groups
(`AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_freedMooreK_addEquiv`).

See more: Freed–Moore, Twisted equivariant matter, Section 10
-/
def Symmorphic.IsRestriction {σ : LatticeSymmetry d} (s : σ.Symmorphic)
    (T : GradedTwistedBundle σ.twist (.trivial _)) (T' : GradedTwistedBundle s.twist (.trivial _)) :
    Prop :=
  let ξ : Bundle.ComplexVectorBundle σ.Torus := T.toTwistedBundle.bundle
  let ξ' : Bundle.ComplexVectorBundle σ.Torus := T'.toTwistedBundle.bundle
  ∃ f : ∀ χ : σ.Torus, ξ'.E χ ≃ₗ[ℂ] ξ.E χ,
    Continuous (fun v : Bundle.TotalSpace ℂ ξ'.E =>
      (⟨v.proj, f v.proj v.snd⟩ : Bundle.TotalSpace ℂ ξ.E)) ∧
    Continuous (fun v : Bundle.TotalSpace ℂ ξ.E =>
      (⟨v.proj, (f v.proj).symm v.snd⟩ : Bundle.TotalSpace ℂ ξ'.E)) ∧
    (∀ (χ : σ.Torus) (v : ξ'.E χ), f χ (T'.grading.toFun χ v) = T.grading.toFun χ (f χ v)) ∧
    ∀ (e : σ.extension.carrier) (g : s.point), σ.extension.ext.rightHom e = s.sec g →
      ∀ {x y : σ.Torus} (h : y = σ.twist.act (σ.extension.ext.rightHom e) x)
        (h' : y = s.twist.act (s.extension.ext.rightHom (s.map e)) x) (v : ξ'.E x),
        f y (T'.toTwistedBundle.op (s.map e) h' v) = T.toTwistedBundle.op e h (f x v)

end LatticeSymmetry

end AltlandZirnbauer

end
