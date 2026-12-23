import Canon.RepresentationTheory.Homological.GroupCohomology.Continuous
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Topology.Algebra.OpenSubgroup

universe u

open CategoryTheory

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- A `G`-module `M` (a representation `A : Rep k G`) is *discrete* when the action map
`G × M → M` is continuous, where `M` carries the discrete topology; equivalently, for a
topological group `G`, the stabiliser of every element of `M` is open, or `M = ⋃ M^H` over the
open subgroups `H` of `G`.

See more: Sharifi, Group and Galois Cohomology, Definition 2.2.2, Proposition 2.2.3, Definitions
2.2.7, 2.2.11 (discrete G-module); Stacks Project, Tag 04JP.
Original citation: Milne, Class Field Theory, §II.4.
See more: Sharifi, Group and Galois Cohomology, Definitions 2.2.2, 2.2.7, 2.2.11 (continuous
cohomology); Weibel, The K-book, Chapter III, 6.10.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.1, 'Two special cases' (2).
See more: Milne, Arithmetic duality theorems, Chapter I, introduction, p. 2.
Original citation: Poonen, Rational Points on Varieties, §1.4.1.
See more: Stacks Project, Tag 04JP and Tag 0DVG.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
def IsDiscrete (A : Rep.{u} k G) : Prop :=
  letI : TopologicalSpace A := ⊥
  Continuous fun p : G × A => A.ρ p.1 p.2

end Rep

/-- The category `Mod_G = C(G)` of *discrete `G`-modules*: the full subcategory of `Rep k G` on
the discrete modules (`Rep.IsDiscrete`); morphisms are all `G`-equivariant `k`-linear maps.

See more: Sharifi, Group and Galois Cohomology, Definition 2.2.2, Proposition 2.2.3, Definitions
2.2.7, 2.2.11 (discrete G-module); Stacks Project, Tag 04JP.
Original citation: Milne, Class Field Theory, §II.4.
See more: Sharifi, Group and Galois Cohomology, Definitions 2.2.2, 2.2.7, 2.2.11 (continuous
cohomology); Weibel, The K-book, Chapter III, 6.10.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.1, 'Two special cases' (2).
See more: Milne, Arithmetic duality theorems, Chapter I, introduction, p. 2.
Original citation: Poonen, Rational Points on Varieties, §1.4.1.
See more: Stacks Project, Tag 04JP and Tag 0DVG.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
abbrev DiscreteRep (k G : Type u) [CommRing k] [Group G] [TopologicalSpace G] :=
  ObjectProperty.FullSubcategory fun A : Rep.{u} k G => A.IsDiscrete

namespace DiscreteRep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The *continuous cohomology* `Hʳ(G, M)` of a discrete `G`-module `M`: the cohomology of the
complex of continuous inhomogeneous cochains `Gʳ → M`, `M` carrying the discrete topology (so a
cochain is a locally constant map); for profinite `G` it is the right derived functor of
`M ↦ M^G` on `Mod_G`.

See more: Sharifi, Group and Galois Cohomology, Definition 2.2.2, Proposition 2.2.3, Definitions
2.2.7, 2.2.11 (discrete G-module); Stacks Project, Tag 04JP.
Original citation: Milne, Class Field Theory, §II.4.
See more: Sharifi, Group and Galois Cohomology, Definitions 2.2.2, 2.2.7, 2.2.11 (continuous
cohomology); Weibel, The K-book, Chapter III, 6.10.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.1, 'Two special cases' (2).
See more: Milne, Arithmetic duality theorems, Chapter I, introduction, p. 2.
Original citation: Poonen, Rational Points on Varieties, §1.4.1.
See more: Stacks Project, Tag 04JP and Tag 0DVG.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
noncomputable def cohomology (M : DiscreteRep k G) (n : ℕ) : ModuleCat k :=
  letI : TopologicalSpace M.obj := ⊥
  haveI : DiscreteTopology M.obj := ⟨rfl⟩
  haveI : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  ContinuousCohomology.inhomogeneousCohomology M.obj M.property n

end DiscreteRep

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The *largest discrete submodule* `M^• = ⋃_{H open in G} M^H` of a `G`-module `M`: the elements
fixed by some open subgroup of `G`, a `G`-stable `k`-submodule (`g M^H = M^{gHg⁻¹}`).

Original citation: Milne, Class Field Theory.
See more: Chirvasitu, Kanda, Projective discrete modules over profinite groups, arXiv:1907.12496, §1,
Remark 1.2 and following text.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
def discretePart (A : Rep.{u} k G) : Subrepresentation A.ρ where
  toSubmodule :=
    { carrier := {a | ∃ H : OpenSubgroup G, ∀ h ∈ H, A.ρ h a = a}
      add_mem' := fun ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ => ⟨H₁ ⊓ H₂, fun h hh => by
        rw [map_add, h₁ h (OpenSubgroup.mem_inf.1 hh).1, h₂ h (OpenSubgroup.mem_inf.1 hh).2]⟩
      zero_mem' := ⟨⊤, fun h _ => map_zero _⟩
      smul_mem' := fun c a ⟨H, hH⟩ => ⟨H, fun h hh => by rw [map_smul, hH h hh]⟩ }
  apply_mem_toSubmodule := by
    rintro g a ⟨H, hH⟩
    refine ⟨H.comap (MulAut.conj g⁻¹).toMonoidHom
      (by show Continuous fun h : G => g⁻¹ * h * g⁻¹⁻¹; fun_prop), fun h hh => ?_⟩
    have hc : A.ρ (g⁻¹ * h * g) a = a := by
      have h' := hH _ (OpenSubgroup.mem_comap.1 hh)
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at h'
      exact h'
    calc A.ρ h (A.ρ g a) = A.ρ (g * (g⁻¹ * h * g)) a := by
          rw [show g * (g⁻¹ * h * g) = h * g by group, map_mul, Module.End.mul_apply]
      _ = A.ρ g a := by rw [map_mul, Module.End.mul_apply, hc]

/-- The *discrete-module functor* `M ↦ M^•` on `G`-modules: `M^•` is the subrepresentation
`Rep.discretePart M`, and a `G`-map `f : M → N` restricts to `M^• → N^•` (an element fixed by an
open `H` has image fixed by `H`).

Original citation: Milne, Class Field Theory.
See more: Chirvasitu, Kanda, Projective discrete modules over profinite groups, arXiv:1907.12496, §1,
Remark 1.2 and following text.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
noncomputable def discretePartFunctor : Rep.{u} k G ⥤ Rep.{u} k G where
  obj A := Rep.of A.discretePart.toRepresentation
  map {A B} f := ConcreteCategory.ofHom (C := Rep.{u} k G)
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (f.hom.toLinearMap.restrict (p := A.discretePart.toSubmodule)
        (q := B.discretePart.toSubmodule) fun a ⟨H, hH⟩ =>
          ⟨H, fun h hh => by
            change B.ρ h (f.hom a) = f.hom a
            rw [← hom_comm_apply, hH h hh]⟩)
      fun g a => Subtype.ext (hom_comm_apply f g a))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `M^• ⟶ M`, natural in the `G`-module `M`: the counit of the adjunction between
the inclusion `Mod_G ⊆ M(G)` and `M ↦ M^•` (`Hom_G(M, N^•) = Hom_G(M, N)` for discrete `M`).

Original citation: Milne, Class Field Theory.
See more: Chirvasitu, Kanda, Projective discrete modules over profinite groups, arXiv:1907.12496, §1,
Remark 1.2 and following text.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
noncomputable def discretePartι : discretePartFunctor ⟶ 𝟭 (Rep.{u} k G) where
  app A := ConcreteCategory.ofHom (C := Rep.{u} k G)
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ A.discretePart.toSubmodule.subtype
      fun _ _ => rfl)
  naturality _ _ _ := rfl

/-- The *discrete-module functor* `M ↦ M^•` from `G`-modules to discrete `G`-modules,
`M(G) → C(G)`: the corestriction of `Rep.discretePartFunctor` to `DiscreteRep k G` (`M^•` is
discrete: each of its elements is fixed by an open subgroup).

Original citation: Milne, Class Field Theory.
See more: Chirvasitu, Kanda, Projective discrete modules over profinite groups, arXiv:1907.12496, §1,
Remark 1.2 and following text.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
noncomputable def toDiscreteRep : Rep.{u} k G ⥤ DiscreteRep k G :=
  ObjectProperty.lift _ discretePartFunctor fun A => by
    let _ : TopologicalSpace (discretePartFunctor.obj A) := ⊥
    have _ : DiscreteTopology (discretePartFunctor.obj A) := ⟨rfl⟩
    show Continuous fun p : G × discretePartFunctor.obj A => (discretePartFunctor.obj A).ρ p.1 p.2
    refine continuous_prod_of_discrete_right.2 fun x => continuous_discrete_rng.2 fun b =>
      isOpen_iff_forall_mem_open.2 fun g₀ hg₀ => ?_
    obtain ⟨H, hH⟩ := x.2
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (H : Set G), fun g hg => ?_,
      H.isOpen.preimage (continuous_const.mul continuous_id),
      by simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe, one_mem]⟩
    have hg₀' : (discretePartFunctor.obj A).ρ g₀ x = b := hg₀
    have hx : (discretePartFunctor.obj A).ρ (g₀⁻¹ * g) x = x := Subtype.ext (hH _ hg)
    change (discretePartFunctor.obj A).ρ g x = b
    calc (discretePartFunctor.obj A).ρ g x
        = (discretePartFunctor.obj A).ρ (g₀ * (g₀⁻¹ * g)) x := by rw [mul_inv_cancel_left]
      _ = (discretePartFunctor.obj A).ρ g₀ ((discretePartFunctor.obj A).ρ (g₀⁻¹ * g) x) := by
          rw [map_mul, Module.End.mul_apply]
      _ = b := by rw [hx, hg₀']

end Rep

/-- The *Galois cohomology group* `H²(L/K) = H²(Gal(L/K), L^×)` of a Galois extension `L/K`
(possibly infinite): continuous cohomology (continuous cochains, `Gal(L/K)` with the Krull
topology) of the discrete `Gal(L/K)`-module `L^×`. The element `x` has open stabiliser because
it is fixed by `Gal(L/K(x))`, open since `K(x)/K` is finite.

Original citation: Milne, Class Field Theory, Chapter III.
See more: Sharifi, Group and Galois Cohomology, Definition 2.4.1, Example 2.4.2.
Catalogue: nt-not-notation-h-2-l-k-for-galois-cohomology-of-the-multiplicative. -/
noncomputable def galoisH2 (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    ModuleCat ℤ :=
  letI : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  haveI : DiscreteTopology (Rep.ofAlgebraAutOnUnits K L) := ⟨rfl⟩
  haveI : ∀ [SMul ℤ (Rep.ofAlgebraAutOnUnits K L)],
      ContinuousConstSMul ℤ (Rep.ofAlgebraAutOnUnits K L) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  ContinuousCohomology.inhomogeneousCohomology (Rep.ofAlgebraAutOnUnits K L) (by
    refine continuous_prod_of_discrete_right.2 fun a => continuous_discrete_rng.2 fun b =>
      isOpen_iff_forall_mem_open.2 fun σ₀ hσ₀ => ?_
    obtain ⟨u, rfl⟩ : ∃ u : Lˣ, (Additive.ofMul u : Rep.ofAlgebraAutOnUnits K L) = a :=
      ⟨Additive.toMul a, rfl⟩
    have : FiniteDimensional K (IntermediateField.adjoin K {(u : L)}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (u : L))
    have hfix : ∀ τ ∈ (IntermediateField.adjoin K {(u : L)}).fixingSubgroup,
        (Rep.ofAlgebraAutOnUnits K L).ρ τ (Additive.ofMul u) = Additive.ofMul u := by
      intro τ hτ
      have hx : τ • (u : L) = u :=
        (mem_fixingSubgroup_iff _).1 hτ _ (IntermediateField.mem_adjoin_simple_self K _)
      have hu : τ • u = u :=
        Units.ext (by
          simp only [AlgEquiv.smul_units_def, AlgEquiv.smul_def, Units.coe_map,
            MonoidHom.coe_coe] at hx ⊢
          exact hx)
      change Additive.ofMul (τ • u) = Additive.ofMul u
      rw [hu]
    refine ⟨(fun σ => σ₀⁻¹ * σ) ⁻¹' (IntermediateField.adjoin K {(u : L)}).fixingSubgroup,
      fun σ hσ => ?_,
      (IntermediateField.fixingSubgroup_isOpen _).preimage (continuous_const.mul continuous_id),
      by simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe, one_mem]⟩
    have hσ₀' : (Rep.ofAlgebraAutOnUnits K L).ρ σ₀ (Additive.ofMul u) = b := hσ₀
    change (Rep.ofAlgebraAutOnUnits K L).ρ σ (Additive.ofMul u) = b
    calc (Rep.ofAlgebraAutOnUnits K L).ρ σ (Additive.ofMul u)
        = (Rep.ofAlgebraAutOnUnits K L).ρ (σ₀ * (σ₀⁻¹ * σ)) (Additive.ofMul u) := by
          rw [mul_inv_cancel_left]
      _ = (Rep.ofAlgebraAutOnUnits K L).ρ σ₀
          ((Rep.ofAlgebraAutOnUnits K L).ρ (σ₀⁻¹ * σ) (Additive.ofMul u)) := by
          rw [map_mul]; rfl
      _ = b := (congrArg _ (hfix _ hσ)).trans hσ₀') 2

@[inherit_doc] scoped[GaloisCohomology] notation "H²(" L:max "/" K:max ")" => galoisH2 K L
