import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# The maximal spectrum as a ringed space, and affine varieties

Over a field `k`, the maximal ideals of a finitely generated `k`-algebra `A` are dense in every
closed subset of `Spec A`, so an open set of `Spec A` is determined by the maximal ideals that it
contains. The ringed space `Specm A` is the space of maximal ideals with the sheaf of `k`-algebras
that this bijection of open sets carries over from `Spec A`.

## Main definitions

* `AlgebraicGeometry.Specm k A`: the maximal spectrum of an affine `k`-algebra, a space with a
  sheaf of commutative `k`-algebras.
* `AlgebraicGeometry.IsAffineVarietyOver`: being isomorphic to some `Specm A`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

open AlgebraicGeometry

namespace MaximalSpectrum

variable {A : Type u} [CommRing A]

/-- The open set `U` of maximal ideals, extended to the largest open set of prime ideals whose
maximal ideals all lie in `U`. -/
def extendOpen (U : Opens (MaximalSpectrum A)) : Opens (PrimeSpectrum A) where
  carrier := (closure (toPrimeSpectrum '' (U : Set (MaximalSpectrum A))ᶜ))ᶜ
  is_open' := isClosed_closure.isOpen_compl

theorem toPrimeSpectrum_mem_extendOpen {U : Opens (MaximalSpectrum A)} {m : MaximalSpectrum A} :
    m.toPrimeSpectrum ∈ extendOpen U ↔ m ∈ U := by
  have h : Topology.IsInducing (toPrimeSpectrum (R := A)) := ⟨rfl⟩
  have := congrArg (m ∈ ·) ((h.closure_eq_preimage_closure_image _).symm.trans
    U.isOpen.isClosed_compl.closure_eq)
  simp only [Set.mem_preimage, Set.mem_compl_iff, eq_iff_iff] at this
  simp [extendOpen, ← SetLike.mem_coe, this]

theorem extendOpen_mono {U V : Opens (MaximalSpectrum A)} (h : U ≤ V) :
    extendOpen U ≤ extendOpen V :=
  Set.compl_subset_compl.2 (closure_mono (Set.image_mono (Set.compl_subset_compl.2 h)))

/-- In a Jacobson ring an open set of prime ideals is the extension of its maximal ideals. -/
theorem extendOpen_eq [IsJacobsonRing A] {U : Opens (MaximalSpectrum A)}
    {V : Opens (PrimeSpectrum A)} (h : ∀ m : MaximalSpectrum A, m.toPrimeSpectrum ∈ V ↔ m ∈ U) :
    extendOpen U = V := by
  refine Opens.ext (compl_injective ?_)
  have e : toPrimeSpectrum '' (U : Set (MaximalSpectrum A))ᶜ =
      (V : Set (PrimeSpectrum A))ᶜ ∩ closedPoints (PrimeSpectrum A) := by
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨fun hv => hm ((h m).1 hv),
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 m.isMaximal⟩
    · rintro ⟨hv, hx⟩
      exact ⟨⟨x.asIdeal, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx⟩,
        fun hu => hv ((h _).2 hu), rfl⟩
  simp only [extendOpen, Opens.coe_mk, compl_compl, e]
  rw [JacobsonSpace.closure_inter_closedPoints_eq_closure
    V.isOpen.isClosed_compl.isLocallyClosed, V.isOpen.isClosed_compl.closure_eq]

theorem extendOpen_iSup [IsJacobsonRing A] {ι : Sort*} (U : ι → Opens (MaximalSpectrum A)) :
    extendOpen (⨆ i, U i) = ⨆ i, extendOpen (U i) :=
  extendOpen_eq fun m => by simp [Opens.mem_iSup, toPrimeSpectrum_mem_extendOpen]

theorem extendOpen_top [IsJacobsonRing A] : extendOpen (⊤ : Opens (MaximalSpectrum A)) = ⊤ :=
  extendOpen_eq fun _ => by simp

theorem extendOpen_inf [IsJacobsonRing A] (U V : Opens (MaximalSpectrum A)) :
    extendOpen (U ⊓ V) = extendOpen U ⊓ extendOpen V :=
  extendOpen_eq fun m => by simp [toPrimeSpectrum_mem_extendOpen]

/-- Extension of open sets as a functor. -/
def extendOpenFunctor (A : Type u) [CommRing A] :
    Opens (MaximalSpectrum A) ⥤ Opens (PrimeSpectrum.Top A) :=
  Monotone.functor fun _ _ => extendOpen_mono

variable (A) in
/-- The sections of the structure sheaf of `Spec A` over the extensions of open sets of maximal
ideals. -/
def structurePresheaf : TopCat.Presheaf CommRingCat.{u} (TopCat.of (MaximalSpectrum A)) :=
  (extendOpenFunctor A).op ⋙ (AlgebraicGeometry.Spec.structureSheaf A).presheaf

variable (A) in
theorem isSheaf_structurePresheaf [IsJacobsonRing A] : (structurePresheaf A).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let F := (AlgebraicGeometry.Spec.structureSheaf A).presheaf
  let E := extendOpenFunctor A
  refine (AlgebraicGeometry.Spec.structureSheaf A).existsUnique_gluing'
    (fun i => E.obj (U i)) (E.obj (iSup U))
    (fun i => E.map (homOfLE (le_iSup U i))) (extendOpen_iSup U).le sf fun i j => ?_
  have e : E.obj (U i) ⊓ E.obj (U j) = E.obj (U i ⊓ U j) := (extendOpen_inf (U i) (U j)).symm
  have hi : Opens.infLELeft (E.obj (U i)) (E.obj (U j)) =
      eqToHom e ≫ E.map (Opens.infLELeft (U i) (U j)) := Subsingleton.elim _ _
  have hj : Opens.infLERight (E.obj (U i)) (E.obj (U j)) =
      eqToHom e ≫ E.map (Opens.infLERight (U i) (U j)) := Subsingleton.elim _ _
  rw [hi, hj, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact congrArg ((Spec.structureSheaf A).obj.map (eqToHom e).op).hom (hsf i j)

end MaximalSpectrum

namespace AlgebraicGeometry

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- A sheaf condition for presheaves of `k`-algebras: it can be checked on the underlying rings. -/
theorem isSheaf_of_isSheaf_comp_forget {X : TopCat.{u}}
    (F : TopCat.Presheaf (CommAlgCat.{u} k) X)
    (h : TopCat.Presheaf.IsSheaf (F ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})) :
    F.IsSheaf :=
  haveI : Limits.PreservesLimitsOfSize.{u, u} (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) :=
    Limits.preservesLimits_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) :
      (commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙ Under.forget _ ≅ _)
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) F).2 h

/-- The map `k → A → O(U)` into the sections of the structure sheaf of `Spec A`. -/
def specScalars (U : (Opens (PrimeSpectrum A))ᵒᵖ) : k →+* (Spec.structureSheaf A).obj.obj U :=
  (@algebraMap A _ _ _ (StructureSheaf.openAlgebra A U)).comp (algebraMap k A)

/-- The structure presheaf of `Spec A` as a presheaf of rings under `k`. -/
def specUnder : (Opens (PrimeSpectrum.Top A))ᵒᵖ ⥤ Under (CommRingCat.of k) where
  obj U := Under.mk (CommRingCat.ofHom (specScalars k A U))
  map i := Under.homMk ((Spec.structureSheaf A).presheaf.map i)
    (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

variable [Algebra.IsAffineAlgebra k A]

/-- The space `Specm A` of an affine algebra `A` over a field `k`, with its sheaf of `k`-algebras.
Its points are the maximal ideals of `A`, the sets `D f = {m | f ∉ m}` are a basis of its
topology, and its sheaf has the sections `A_f` over `D f`: over an open set `U` the sections are
those of the structure sheaf of `Spec A` over the only open set of prime ideals that has the same
maximal ideals as `U`, and `k` acts on them through `A`.

See more: clay-harmonic-analysis-trace-formula p.301
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.92.
See more: Stacks Project, Tag 01HR -/
def Specm : SheafedSpace (CommAlgCat.{u} k) where
  carrier := TopCat.of (MaximalSpectrum A)
  presheaf := (MaximalSpectrum.extendOpenFunctor A).op ⋙ specUnder k A ⋙
    (commAlgCatEquivUnder (CommRingCat.of k)).inverse
  IsSheaf :=
    haveI := isJacobsonRing_of_finiteType (A := k) (B := A)
    isSheaf_of_isSheaf_comp_forget k _ (MaximalSpectrum.isSheaf_structurePresheaf A)

variable {k}

/-- An affine variety over a field `k`: a space `X` with a sheaf of commutative `k`-algebras that
is isomorphic, as such a ringed space over `k`, to `Specm A` for an affine `k`-algebra `A`.

See more: clay-harmonic-analysis-trace-formula p.301
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.92.
See more: Stacks Project, Tag 01HR -/
def IsAffineVarietyOver (X : SheafedSpace.{u + 1, u, u} (CommAlgCat.{u} k)) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.IsAffineAlgebra k A),
    Nonempty (X ≅ Specm k A)

end AlgebraicGeometry
