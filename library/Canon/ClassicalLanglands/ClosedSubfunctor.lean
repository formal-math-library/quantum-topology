/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Closure

/-!
# Closed subfunctors and the Zariski topology on points

Let `F` be a functor from commutative `k`-algebras to types.  A subfunctor `Z` of `F` is closed if,
for every point `x` of `F` in an algebra `R`, the locus of `Spec R` where `x` lies in `Z` is the
closed subscheme of some ideal of `R`.  The `k`-points of closed subfunctors are the closed sets of
the Zariski topology on `F(k)`, and every set of `k`-points has a smallest closed subfunctor
containing it, its closure.  On the points of an affine scheme this is cut out by the functions
vanishing at the given points, so it is reduced when `k` is.

## Main definitions

* `AlgebraicGeometry.IsClosedSubfunctor`: the subfunctor is cut out by an ideal on every point.
* `AlgebraicGeometry.pointsClosure`: the smallest closed subfunctor containing given `k`-points.
* `AlgebraicGeometry.zariskiTopologyPoints`: the Zariski topology on `F(k)`.
-/

universe u w

open CategoryTheory Topology

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type w}

/-- A subfunctor `Z` of a functor `F` on commutative `k`-algebras is closed (the inclusion is a
closed immersion): for every point `x` of `F` in an algebra `R` there is an ideal `I` of `R` such
that the image of `x` along a map `φ : R ⟶ S` lies in `Z` exactly when `φ` kills `I`, that is,
when `Spec S → Spec R` factors through the closed subscheme of `I`.

See more: zhu-intro-affine-grassmannians p.6; standard -/
def IsClosedSubfunctor (Z : Subfunctor F) : Prop :=
  ∀ (R : CommAlgCat.{u} k) (x : F.obj R), ∃ I : Ideal R,
    ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), F.map φ x ∈ Z.obj S ↔ ∀ a ∈ I, φ a = 0

variable (F) in
/-- The closure of a set of `k`-points of `F` as a subfunctor: the smallest closed subfunctor of `F`
containing all of them.

See more: standard textbooks -/
def pointsClosure (s : Set (F.obj (CommAlgCat.of k k))) : Subfunctor F :=
  sInf {Z | IsClosedSubfunctor Z ∧ s ⊆ Z.obj (CommAlgCat.of k k)}

theorem mem_pointsClosure {s : Set (F.obj (CommAlgCat.of k k))} {R : CommAlgCat.{u} k}
    {x : F.obj R} :
    x ∈ (pointsClosure F s).obj R ↔
      ∀ Z : Subfunctor F, IsClosedSubfunctor Z → s ⊆ Z.obj (CommAlgCat.of k k) → x ∈ Z.obj R := by
  simp only [pointsClosure, Subfunctor.sInf_obj, Set.sInf_eq_sInter, Set.sInter_image,
    Set.mem_iInter, Set.mem_ofPred_eq, and_imp]

theorem subset_pointsClosure (s : Set (F.obj (CommAlgCat.of k k))) :
    s ⊆ (pointsClosure F s).obj (CommAlgCat.of k k) :=
  fun _ hx => mem_pointsClosure.2 fun _ _ hs => hs hx

theorem pointsClosure_le {s : Set (F.obj (CommAlgCat.of k k))} {Z : Subfunctor F}
    (hZ : IsClosedSubfunctor Z) (hs : s ⊆ Z.obj (CommAlgCat.of k k)) : pointsClosure F s ≤ Z :=
  sInf_le ⟨hZ, hs⟩

theorem pointsClosure_mono {s t : Set (F.obj (CommAlgCat.of k k))} (h : s ⊆ t) :
    pointsClosure F s ≤ pointsClosure F t :=
  fun _ _ hx => mem_pointsClosure.2 fun _ hZ ht => mem_pointsClosure.1 hx _ hZ (h.trans ht)

/-- An intersection of closed subfunctors is closed: the ideals add up. -/
theorem IsClosedSubfunctor.sInf {C : Set (Subfunctor F)} (h : ∀ Z ∈ C, IsClosedSubfunctor Z) :
    IsClosedSubfunctor (sInf C) := by
  intro R x
  choose I hI using fun Z : C => h Z.1 Z.2 R x
  refine ⟨⨆ Z, I Z, fun S φ => ?_⟩
  simp only [Subfunctor.sInf_obj, Set.sInf_eq_sInter, Set.sInter_image, Set.mem_iInter]
  refine ⟨fun hx a ha => ?_, fun hφ Z hZ => (hI ⟨Z, hZ⟩ S φ).2 fun a ha => hφ a ?_⟩
  · have : ⨆ Z, I Z ≤ RingHom.ker φ.hom := iSup_le fun Z b hb => (hI Z S φ).1 (hx Z.1 Z.2) b hb
    exact this ha
  · exact Submodule.mem_iSup_of_mem (p := I) ⟨Z, hZ⟩ ha

/-- The closure is closed. -/
theorem isClosedSubfunctor_pointsClosure (s : Set (F.obj (CommAlgCat.of k k))) :
    IsClosedSubfunctor (pointsClosure F s) :=
  IsClosedSubfunctor.sInf fun _ hZ => hZ.1

/-- The subfunctor with no points over non-zero algebras is closed. -/
theorem exists_isClosedSubfunctor_empty :
    ∃ Z : Subfunctor F, IsClosedSubfunctor Z ∧
      ∀ R : CommAlgCat.{u} k, Nontrivial R → Z.obj R = ∅ := by
  refine ⟨{ obj := fun R => {_x | (1 : R) = 0}, map := fun {_ S} φ _ h => ?_ },
    fun R x => ⟨⊤, fun S φ => ?_⟩, fun R _ => ?_⟩
  · exact Set.mem_ofPred_eq ▸ (by
      rw [Set.mem_ofPred_eq] at h
      rw [← map_one φ.hom, h, map_zero] : (1 : S) = 0)
  · show (1 : S) = 0 ↔ _
    refine ⟨fun h a _ => ?_, fun h => by simpa using h 1 Submodule.mem_top⟩
    rw [← mul_one (φ a), h, mul_zero]
  · exact Set.eq_empty_of_forall_notMem fun _ h => by
      rw [Set.mem_ofPred_eq] at h
      exact one_ne_zero h

/-- Two closed subfunctors lie in a third which, over a domain, has exactly the points of the
two: on each point the product of the two ideals cuts it out. -/
theorem IsClosedSubfunctor.exists_union {Z₁ Z₂ : Subfunctor F} (h₁ : IsClosedSubfunctor Z₁)
    (h₂ : IsClosedSubfunctor Z₂) :
    ∃ Z : Subfunctor F, IsClosedSubfunctor Z ∧
      ∀ R : CommAlgCat.{u} k, IsDomain R → Z.obj R = Z₁.obj R ∪ Z₂.obj R := by
  choose I hI using h₁
  choose J hJ using h₂
  have key : ∀ {R S : CommAlgCat.{u} k} (x : F.obj R) (φ : R ⟶ S),
      I S (F.map φ x) = (I R x).map φ.hom ∧ J S (F.map φ x) = (J R x).map φ.hom := by
    intro R S x φ
    have aux : ∀ {Z : Subfunctor F} {K : ∀ R : CommAlgCat.{u} k, F.obj R → Ideal R},
        (∀ R x T (ψ : R ⟶ T), F.map ψ x ∈ Z.obj T ↔ ∀ a ∈ K R x, ψ a = 0) →
        K S (F.map φ x) = (K R x).map φ.hom := by
      intro Z K hK
      apply le_antisymm
      · intro a ha
        let π : S ⟶ CommAlgCat.of k (S ⧸ (K R x).map φ.hom) :=
          CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
        have hmem : F.map π (F.map φ x) ∈ Z.obj _ := by
          rw [← Functor.map_comp_apply]
          exact (hK _ _ _ _).2 fun b hb =>
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hb)
        exact Ideal.Quotient.eq_zero_iff_mem.1 ((hK _ _ _ π).1 hmem a ha)
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        let π : S ⟶ CommAlgCat.of k (S ⧸ K S (F.map φ x)) :=
          CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
        have hmem : F.map (φ ≫ π) x ∈ Z.obj _ := by
          rw [Functor.map_comp_apply]
          exact (hK _ _ _ π).2 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
        exact (Ideal.Quotient.eq_zero_iff_mem (I := K S (F.map φ x))).1 ((hK _ _ _ (φ ≫ π)).1 hmem b hb)
    exact ⟨aux hI, aux hJ⟩
  refine ⟨{ obj := fun R => {x | I R x * J R x = ⊥}, map := fun {R S} φ x hx => ?_ },
    fun R x => ⟨I R x * J R x, fun S φ => ?_⟩, fun R hR => ?_⟩
  · show I S (F.map φ x) * J S (F.map φ x) = ⊥
    rw [(key x φ).1, (key x φ).2, ← Ideal.map_mul, show I R x * J R x = ⊥ from hx, Ideal.map_bot]
  · show I S (F.map φ x) * J S (F.map φ x) = ⊥ ↔ _
    rw [(key x φ).1, (key x φ).2, ← Ideal.map_mul, eq_bot_iff, Ideal.map_le_iff_le_comap]
    exact ⟨fun h a ha => by simpa using h ha, fun h a ha => by simpa using h a ha⟩
  · ext x
    have hx : ∀ {Z : Subfunctor F} {K : Ideal R},
        (∀ T (ψ : R ⟶ T), F.map ψ x ∈ Z.obj T ↔ ∀ a ∈ K, ψ a = 0) →
        (x ∈ Z.obj R ↔ K = ⊥) := by
      intro Z K hK
      simpa [Submodule.eq_bot_iff] using hK R (𝟙 R)
    show I R x * J R x = ⊥ ↔ _
    rw [Ideal.mul_eq_bot, Set.mem_union, hx (hI R x), hx (hJ R x)]

variable (F) in
/-- The Zariski topology on the `k`-points of `F`, for a domain `k`: the closed sets are the sets
of `k`-points of closed subfunctors of `F`.

On an ind-scheme the colimit topology, where a set is closed if it meets every closed subscheme of
finite type in a closed set, can have more closed sets. On the affine Grassmannian both have the same
closures of Schubert cells and of semi-infinite orbits
(`HopfAlgebra.BorelTorus.schubertCells_semiInfiniteOrbits_indTopologyPoints`).

See more: standard textbooks -/
@[implicit_reducible]
def zariskiTopologyPoints [IsDomain k] : TopologicalSpace (F.obj (CommAlgCat.of k k)) :=
  TopologicalSpace.ofClosed {s | ∃ Z : Subfunctor F, IsClosedSubfunctor Z ∧
      Z.obj (CommAlgCat.of k k) = s}
    (by
      obtain ⟨Z, hZ, hZ₀⟩ := exists_isClosedSubfunctor_empty (F := F)
      exact ⟨Z, hZ, hZ₀ _ inferInstance⟩)
    (fun A hA => ⟨sInf {Z | IsClosedSubfunctor Z ∧ Z.obj (CommAlgCat.of k k) ∈ A},
      IsClosedSubfunctor.sInf fun _ h => h.1, by
        ext x
        simp only [Subfunctor.sInf_obj, Set.sInf_eq_sInter, Set.sInter_image, Set.mem_iInter,
          Set.mem_sInter]
        refine ⟨fun h s hs => ?_, fun h Z hZ => h _ hZ.2⟩
        obtain ⟨Z, hZ, rfl⟩ := hA hs
        exact h Z ⟨hZ, hs⟩⟩)
    (fun _ ⟨Z₁, h₁, e₁⟩ _ ⟨Z₂, h₂, e₂⟩ => by
      obtain ⟨Z, hZ, hU⟩ := h₁.exists_union h₂
      exact ⟨Z, hZ, by rw [← e₁, ← e₂]; exact hU _ inferInstance⟩)

theorem isClosed_zariskiTopologyPoints_iff [IsDomain k]
    {s : Set (F.obj (CommAlgCat.of k k))} :
    IsClosed[zariskiTopologyPoints F] s ↔
      ∃ Z : Subfunctor F, IsClosedSubfunctor Z ∧ Z.obj (CommAlgCat.of k k) = s := by
  rw [← @isOpen_compl_iff _ _ (zariskiTopologyPoints F)]
  show sᶜᶜ ∈ _ ↔ _
  rw [compl_compl]
  rfl

/-- The `k`-points of the closure are the Zariski closure of the points. -/
theorem pointsClosure_obj_eq_closure [IsDomain k] (s : Set (F.obj (CommAlgCat.of k k))) :
    (pointsClosure F s).obj (CommAlgCat.of k k) = closure[zariskiTopologyPoints F] s := by
  refine Set.Subset.antisymm ?_ ?_
  · obtain ⟨Z, hZ, e⟩ := isClosed_zariskiTopologyPoints_iff.1
      (@isClosed_closure _ (zariskiTopologyPoints F) s)
    rw [← e]
    exact pointsClosure_le hZ (e ▸ @subset_closure _ (zariskiTopologyPoints F) s) _
  · exact @closure_minimal _ (zariskiTopologyPoints F) _ _ (subset_pointsClosure s)
      (isClosed_zariskiTopologyPoints_iff.2 ⟨_, isClosedSubfunctor_pointsClosure s, rfl⟩)

end AlgebraicGeometry
