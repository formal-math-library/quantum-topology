/-
Tests for preservation of orientation at a point and for fundamental classes.
-/
import Canon.Export.Manifold.Orientation
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.TopManifold.CircleCycle
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.EuclideanOrientationPair
import Canon.TopManifold.OrientationPreserving.Sanity
import Canon.TopManifold.ROrientation.Sanity
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Tests for `Export.Manifold.PreservesOrientationAt` and `Export.Manifold.IsFundamentalClass`

* The choice of the neighbourhood and of the class in the definition is harmless
  (`preservesOrientationAt_map_eq`).
* The identity preserves orientation at `x` exactly when the two generators at `x` agree
  (`preservesOrientationAt_id_iff`); composites preserve (`preservesOrientationAt_comp`).
* Values: the reflection of `ℝⁿ` preserves from an orientation to its negative and to no other
  (`preservesOrientationAt_reflect`, `not_preservesOrientationAt_reflect`).  Non-example: a
  constant map in positive dimension (`not_preservesOrientationAt_const`).
* Preservation on all of Euclidean space in the sense of `TopManifold.Orientation.PreservesOn`
  gives preservation at every point, and conversely for continuous injective maps
  (`preservesOrientationAt_of_preservesOn`, `preservesOn_of_preservesOrientationAt`).
* The reversed orientation is an involution without fixed points (`reverseOrientation_spec`).
* A fundamental class maps to one in the sense of `TopManifold.IsRelativeFundamentalClass`
  (`isFundamentalClass_isRelativeFundamentalClass`), and when the boundary is empty the two
  conditions agree (`isFundamentalClass_iff_isRelativeFundamentalClass`).
* The circle has exactly one fundamental class for the orientation of its loop, the class of the
  loop (`exists_isFundamentalClass_circle`).
* A class is fundamental for some orientation exactly when it gives a generator at every point
  (`exists_isFundamentalClass_iff`).
* A point has exactly one fundamental class for each orientation (`existsUnique_isFundamentalClass_point`);
  the negative of a fundamental class belongs to the negative orientation
  (`isFundamentalClass_neg`); zero is none on a nonempty manifold
  (`not_isFundamentalClass_zero`).
-/

namespace Export.Manifold

open AlgebraicTopology Set Topology CategoryTheory TopManifold DoubleModels

section Laws

variable {n : ℕ} {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {o : ROrientation ℤ n M} {o' : ROrientation ℤ n N} {o'' : ROrientation ℤ n P}
  {f : M → N} {x : M}

/-- The choices are harmless: on every admissible neighbourhood every class over the source
generator goes to the target generator. -/
theorem preservesOrientationAt_map_eq [T1Space M] (h : PreservesOrientationAt o o' f x)
    {V : Set M} (hV : IsOpen V) (hx : x ∈ V) (hc : ContinuousOn f V)
    (hne : ∀ y ∈ V, f y = f x → y = x) (β : homologyAlong ℤ ({(⟨x, hx⟩ : V)} : Set V) n)
    (hβ : (homologyAlong.map ℤ (Subtype.val : V → M) continuous_subtype_val
      Subtype.val_injective (⟨x, hx⟩ : V) n).hom β = (o.toFun x).val) :
    (relativeHomology.map ℤ (⟨fun y => f y.1, hc.domRestrict⟩ : C(V, N))
      (subset_univ ({(⟨x, hx⟩ : V)}ᶜ : Set V)) (subset_univ ({f x}ᶜ : Set N)) (mapsTo_univ _ _)
      (fun (y : V) hy h =>
        hy (show y = ⟨x, hx⟩ from Subtype.ext (hne y.1 y.2 (mem_singleton_iff.1 h)))) n).hom β =
      (o'.toFun (f x)).val := by
  obtain ⟨U, hU, hxU, hcU, hneU, α, hα, hfα⟩ := h
  let g : ↥(U ∩ V) → M := Subtype.val
  let iU : ↥(U ∩ V) → U := inclusion inter_subset_left
  let iV : ↥(U ∩ V) → V := inclusion inter_subset_right
  have hiU : Continuous iU := continuous_inclusion inter_subset_left
  have hiV : Continuous iV := continuous_inclusion inter_subset_right
  let z : ↥(U ∩ V) := ⟨x, hxU, hx⟩
  obtain ⟨γ, hγ⟩ := (homologyAlong.bijective_map ℤ g (hU.inter hV).isOpenEmbedding_subtypeVal z
    n).2 (o.toFun x).val
  have eU : (homologyAlong.map ℤ iU hiU (inclusion_injective _) z n).hom γ = α := by
    apply (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal (iU z) n).1
    rw [homologyAlong.map_map]
    exact hγ.trans hα.symm
  have eV : (homologyAlong.map ℤ iV hiV (inclusion_injective _) z n).hom γ = β := by
    apply (homologyAlong.bijective_map ℤ _ hV.isOpenEmbedding_subtypeVal (iV z) n).1
    rw [homologyAlong.map_map]
    exact hγ.trans hβ.symm
  rw [← eV, ← hfα, ← eU]
  exact relativeHomology.map_map_eq_map_map ℤ (⟨iV, hiV⟩ : C(↥(U ∩ V), V)) _
    (⟨iU, hiU⟩ : C(↥(U ∩ V), U)) _ rfl _ _ _ _ _ _ _ _ _ _ _ _ n γ

/-- The identity preserves orientation at a point exactly when the generators there agree. -/
theorem preservesOrientationAt_id_iff [T1Space M] (o o₁ : ROrientation ℤ n M) (x : M) :
    PreservesOrientationAt o o₁ id x ↔ (o.toFun x).val = (o₁.toFun x).val := by
  constructor
  · rintro ⟨U, hU, hx, hc, hne, α, hα, hfα⟩
    exact hα.symm.trans hfα
  · intro h
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : ↥(univ : Set M) → M)
      isOpen_univ.isOpenEmbedding_subtypeVal ⟨x, mem_univ x⟩ n).2 (o.toFun x).val
    exact ⟨univ, isOpen_univ, mem_univ x, continuous_id.continuousOn, fun y _ hy => hy, α, hα,
      hα.trans h⟩

/-- Composites of maps which preserve orientation preserve it. -/
theorem preservesOrientationAt_comp [T1Space M] [T1Space N] (h : PreservesOrientationAt o o' f x)
    {g : N → P} (h' : PreservesOrientationAt o' o'' g (f x)) :
    PreservesOrientationAt o o'' (g ∘ f) x := by
  have hh := h
  obtain ⟨U, hU, hx, hc, hne, -⟩ := hh
  obtain ⟨W, hW, hfx, hcg, hneg, β, hβ, hgβ⟩ := h'
  let S : Set M := U ∩ f ⁻¹' W
  have hS : IsOpen S := hc.isOpen_inter_preimage hU hW
  have hxS : x ∈ S := ⟨hx, hfx⟩
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : S → M)
    hS.isOpenEmbedding_subtypeVal ⟨x, hxS⟩ n).2 (o.toFun x).val
  have hfS := preservesOrientationAt_map_eq h hS hxS (hc.mono inter_subset_left)
    (fun y hy => hne y hy.1) α hα
  let F : C(S, W) :=
    ⟨fun y => ⟨f y.1, y.2.2⟩, ((hc.mono inter_subset_left).domRestrict).subtype_mk _⟩
  have hF : MapsTo F ({(⟨x, hxS⟩ : S)}ᶜ : Set S) ({(⟨f x, hfx⟩ : W)}ᶜ : Set W) :=
    fun y hy h => hy (show y = ⟨x, hxS⟩ from
      Subtype.ext (hne y.1 y.2.1 (congrArg Subtype.val (mem_singleton_iff.1 h))))
  have hgf : ∀ y ∈ S, (g ∘ f) y = (g ∘ f) x → y = x := fun y hy e =>
    hne y hy.1 (hneg (f y) hy.2 e)
  refine ⟨S, hS, hxS, hcg.comp (hc.mono inter_subset_left) fun y hy => hy.2, hgf, α, hα, ?_⟩
  have e : (relativeHomology.map ℤ F (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hF n).hom α
      = β := by
    apply (homologyAlong.bijective_map ℤ _ hW.isOpenEmbedding_subtypeVal ⟨f x, hfx⟩ n).1
    refine Eq.trans ?_ hβ.symm
    rw [← hfS]
    exact (congrArg (fun φ : homologyAlong ℤ ({(⟨x, hxS⟩ : S)} : Set S) n ⟶
      homologyAlong ℤ ({f x} : Set N) n => φ.hom α) (relativeHomology.map_comp ℤ F
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) (subset_univ _)
      (subset_univ ({(⟨f x, hfx⟩ : W)}ᶜ : Set W)) (subset_univ ({f x}ᶜ : Set N)) (mapsTo_univ _ _) hF
      (mapsTo_univ _ _) (fun y hy h => hy (Subtype.ext (mem_singleton_iff.1 h))) n)).symm
  change _ = (o''.toFun (g (f x))).val
  rw [← hgβ, ← e]
  exact congrArg (fun φ : homologyAlong ℤ ({(⟨x, hxS⟩ : S)} : Set S) n ⟶
    homologyAlong ℤ ({g (f x)} : Set P) n => φ.hom α) (relativeHomology.map_comp ℤ F
    (⟨fun y => g y.1, hcg.domRestrict⟩ : C(W, P)) (subset_univ _)
    (subset_univ ({(⟨f x, hfx⟩ : W)}ᶜ : Set W)) (subset_univ ({g (f x)}ᶜ : Set P)) (mapsTo_univ _ _) hF
    (mapsTo_univ _ _)
    (fun (y : W) hy h => hy (show y = ⟨f x, hfx⟩ from
      Subtype.ext (hneg y.1 y.2 (mem_singleton_iff.1 h)))) n)

/-- Reversing twice gives the orientation back, and on a manifold the reversed orientation is
different at every point. -/
theorem reverseOrientation_spec (o : ROrientation ℤ n M) :
    reverseOrientation (reverseOrientation o) = o ∧ ∀ [T2Space M] {x : M}
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), x ∈ e.source →
      ((reverseOrientation o).toFun x).val ≠ (o.toFun x).val :=
  ⟨(rOrientation_eq_iff _ _).2 fun _ => neg_neg _,
    fun e hx => neg_localOrientation_int_ne e hx (o.toFun _)⟩

/-- The identity carries an orientation to its reverse nowhere on a manifold. -/
theorem not_preservesOrientationAt_id_reverseOrientation [T2Space M] (o : ROrientation ℤ n M)
    {x : M} (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hx : x ∈ e.source) :
    ¬ PreservesOrientationAt o (reverseOrientation o) id x := fun h =>
  (reverseOrientation_spec o).2 e hx ((preservesOrientationAt_id_iff o _ x).1 h).symm

/-- The negative of a fundamental class is one for the negative orientation. -/
theorem isFundamentalClass_neg {o₁ : ROrientation ℤ n M}
    (ho : ∀ x, (o₁.toFun x).val = -(o.toFun x).val) {z} (hz : IsFundamentalClass o z) :
    IsFundamentalClass o₁ (-z) := fun x => by
  erw [map_neg, map_neg, hz x]
  exact (ho x).symm

/-- **The classes without a given orientation.** A class is fundamental for some orientation
exactly when its image at every point generates the local homology, and it then determines the
generators of that orientation. -/
theorem exists_isFundamentalClass_iff (z) :
    (∃ o₁ : ROrientation ℤ n M, IsFundamentalClass o₁ z) ↔ ∀ x : M, Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ (univ : Set M) ({x}ᶜ : Set M) (subset_univ _) n).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩ :
            C(M, (univ : Set M))))).hom z)} = ⊤ := by
  constructor
  · rintro ⟨o₁, h⟩ x
    rw [h x]
    exact (o₁.toFun x).span_eq_top
  · intro h
    let w := ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨fun y => ⟨y, mem_univ y⟩,
        continuous_id.subtype_mk _⟩ : C(M, (univ : Set M))))).hom z)
    have hres : ∀ y : M, (homologyAlong.restrict ℤ (subset_univ ({y} : Set M)) n).hom
        ((relativeHomology.fromAbsolute ℤ (univ : Set M) (univ : Set M)ᶜ (subset_univ _) n).hom w) =
          (relativeHomology.fromAbsolute ℤ (univ : Set M) ({y}ᶜ : Set M) (subset_univ _) n).hom w :=
      fun y => congrArg (fun φ : (singularChainComplexB ℤ (univ : Set M)).homology n ⟶
          homologyAlong ℤ ({y} : Set M) n => φ.hom w)
        (relativeHomology.fromAbsolute_comp_map_id ℤ (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
          (fun _ hz => compl_subset_compl.2 (subset_univ ({y} : Set M)) hz) n)
    refine ⟨⟨fun x => ⟨_, h x⟩, fun x => ⟨univ, isOpen_univ, mem_univ x,
      (relativeHomology.fromAbsolute ℤ (univ : Set M) (univ : Set M)ᶜ (subset_univ _) n).hom w,
      fun y _ => ?_, fun y _ => hres y⟩⟩, fun x => rfl⟩
    exact (congrArg (fun c => Submodule.span ℤ {c}) (hres y)).trans (h y)

/-- **Non-example.** Zero is not a fundamental class of a nonempty manifold. -/
theorem not_isFundamentalClass_zero {x : M}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hx : x ∈ e.source) [T2Space M] :
    ¬ IsFundamentalClass o 0 := fun h => by
  have h0 := h x
  erw [map_zero, map_zero] at h0
  exact neg_localOrientation_int_ne e hx (o.toFun x) (by rw [← h0, neg_zero])

/-- A fundamental class maps to a relative fundamental class of the pair formed by the manifold
and its boundary, for an orientation of the interior with the same generators. -/
theorem isFundamentalClass_isRelativeFundamentalClass {z} (hz : IsFundamentalClass o z)
    (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ)
    (hμ : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (μ.toFun x).val = (o.toFun x.1).val) :
    IsRelativeFundamentalClass μ
      ((relativeHomology.fromAbsolute ℤ (univ : Set M) (manifoldBoundary n M) (subset_univ _)
        n).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨fun y => ⟨y, mem_univ y⟩,
            continuous_id.subtype_mk _⟩ : C(M, (univ : Set M))))).hom z)) := fun x => by
  refine Eq.trans ?_ (hμ x).symm
  rw [← hz x.1]
  exact congrArg (fun φ : (singularChainComplexB ℤ (univ : Set M)).homology n ⟶
      homologyAlong ℤ ({x.1} : Set M) n => φ.hom _) (relativeHomology.fromAbsolute_comp_map_id ℤ
    (subset_univ (manifoldBoundary n M)) (subset_univ ({x.1}ᶜ : Set M)) (mapsTo_univ _ _)
    (fun y hy hyx => x.2 ((mem_singleton_iff.1 hyx : y = x.1) ▸ hy)) n)

/-- Without boundary a class is fundamental exactly when its image is a relative fundamental
class. -/
theorem isFundamentalClass_iff_isRelativeFundamentalClass (hB : manifoldBoundary n M = ∅) (z)
    (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ)
    (hμ : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (μ.toFun x).val = (o.toFun x.1).val) :
    IsFundamentalClass o z ↔ IsRelativeFundamentalClass μ
      ((relativeHomology.fromAbsolute ℤ (univ : Set M) (manifoldBoundary n M) (subset_univ _)
        n).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨fun y => ⟨y, mem_univ y⟩,
            continuous_id.subtype_mk _⟩ : C(M, (univ : Set M))))).hom z)) := by
  refine ⟨fun h => isFundamentalClass_isRelativeFundamentalClass h μ hμ, fun h x => ?_⟩
  have hx : x ∈ (manifoldBoundary n M)ᶜ := by rw [hB]; simp
  refine Eq.trans ?_ ((h ⟨x, hx⟩).trans (hμ ⟨x, hx⟩))
  exact (congrArg (fun φ : (singularChainComplexB ℤ (univ : Set M)).homology n ⟶
      homologyAlong ℤ ({x} : Set M) n => φ.hom _) (relativeHomology.fromAbsolute_comp_map_id ℤ
    (subset_univ (manifoldBoundary n M)) (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _)
    (fun y hy hyx => hx ((mem_singleton_iff.1 hyx : y = x) ▸ hy)) n)).symm

end Laws

section Euclidean

variable {n : ℕ}

/-- Preservation on all of Euclidean space gives preservation at every point. -/
theorem preservesOrientationAt_of_preservesOn
    {o o' : Orientation n (EuclideanSpace ℝ (Fin n))}
    {ν ν' : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))}
    (hν : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o.toFun x).val = (ν.toFun x.1).val)
    (hν' : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o'.toFun x).val = (ν'.toFun x.1).val)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (h : o.PreservesOn o' f univ)
    (x : EuclideanSpace ℝ (Fin n)) : PreservesOrientationAt ν ν' f x := by
  have hint := mem_manifoldInterior_euclidean (n := n)
  obtain ⟨hm, hc, hi, -⟩ := (Orientation.preservesOn_iff_of_isOpen isOpen_univ).1 h
  let c : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) →
      ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := fun y => ⟨y.1, hint _⟩
  let lift : EuclideanSpace ℝ (Fin n) → {x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) //
      (x : EuclideanSpace ℝ (Fin n)) ∈ (univ : Set _)} := fun y => ⟨⟨y, hint y⟩, trivial⟩
  have hlift : Continuous lift := (continuous_id.subtype_mk _).subtype_mk _
  have hfc : Continuous f := ((continuous_subtype_val.comp hc).comp hlift : _)
  have hfi : Function.Injective f := fun a b e =>
    congrArg (fun y : {x : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) //
        (x : EuclideanSpace ℝ (Fin n)) ∈ (univ : Set _)} => y.1.1)
      (@hi ⟨⟨a, hint a⟩, trivial⟩ ⟨⟨b, hint b⟩, trivial⟩ (Subtype.ext e))
  let w : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) := ⟨x, mem_univ x⟩
  let g : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) →
      ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := fun y => ⟨f y.1, hint _⟩
  have hcc : Continuous c := continuous_subtype_val.subtype_mk _
  have hci : Function.Injective c := fun a b e =>
    Subtype.ext (congrArg (fun y : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) => y.1) e)
  have hgc : Continuous g := (hfc.comp continuous_subtype_val).subtype_mk _
  have hgi : Function.Injective g := fun a b e =>
    Subtype.ext (hfi (congrArg Subtype.val e))
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ isOpen_univ.isOpenEmbedding_subtypeVal
    w n).2 (ν.toFun x).val
  have h1 : (homologyAlong.map ℤ c hcc hci w n).hom α = (o.toFun (c w)).val := by
    refine (homologyAlong.bijective_map ℤ _
      (manifoldInterior_euclideanSpace n ▸ isOpen_univ :
        IsOpen (manifoldInterior n (EuclideanSpace ℝ (Fin n)))).isOpenEmbedding_subtypeVal (c w) n).1 ?_
    rw [homologyAlong.map_map]
    exact hα.trans (hν (c w)).symm
  have h2 := TopManifold.PreservesOn.map_eq h isOpen_univ c hcc hci (fun _ => trivial) g hgc hgi
    (fun _ => rfl) w α h1
  refine ⟨univ, isOpen_univ, mem_univ x, hfc.continuousOn, fun y _ e => hfi e, α, hα, ?_⟩
  rw [← hν' (g w), ← h2, homologyAlong.map_map]
  rfl

/-- Conversely, a continuous injective map which preserves orientation at every point preserves
it on all of Euclidean space. -/
theorem preservesOn_of_preservesOrientationAt
    {o o' : Orientation n (EuclideanSpace ℝ (Fin n))}
    {ν ν' : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))}
    (hν : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o.toFun x).val = (ν.toFun x.1).val)
    (hν' : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      n).hom (o'.toFun x).val = (ν'.toFun x.1).val)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (hfi : Function.Injective f) (h : ∀ x, PreservesOrientationAt ν ν' f x) :
    o.PreservesOn o' f univ := by
  have hint := mem_manifoldInterior_euclidean (n := n)
  have hopen : IsOpen (manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    manifoldInterior_euclideanSpace n ▸ isOpen_univ
  refine (Orientation.preservesOn_iff_of_isOpen isOpen_univ).2 ⟨fun x _ => hint _,
    (hf.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _,
    fun a b e => Subtype.ext (Subtype.ext (hfi (congrArg Subtype.val e))), fun x => ?_⟩
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _
    (isOpenEmbedding_val_of_isOpen (M := EuclideanSpace ℝ (Fin n)) isOpen_univ) x n).2
    (o.toFun x.1).val
  refine ⟨α, hα, (homologyAlong.bijective_map ℤ _ hopen.isOpenEmbedding_subtypeVal _ n).1 ?_⟩
  let g : {y : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) //
      (y : EuclideanSpace ℝ (Fin n)) ∈ (univ : Set _)} →
        ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) := fun y => ⟨f y.1.1, hint _⟩
  have hg : Continuous g :=
    (hf.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hgi : Function.Injective g :=
    fun a b e => Subtype.ext (Subtype.ext (hfi (congrArg Subtype.val e)))
  let w : {y : ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) //
      (y : EuclideanSpace ℝ (Fin n)) ∈ (univ : Set _)} → ↥(univ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun y => ⟨y.1.1, y.2⟩
  have hw : Continuous w := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hwi : Function.Injective w :=
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  have hsrc : (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective (w x)
      n).hom ((homologyAlong.map ℤ w hw hwi x n).hom α) = (ν.toFun x.1.1).val :=
    (homologyAlong.map_map ℤ w hw hwi Subtype.val continuous_subtype_val Subtype.val_injective
      x n α).trans ((homologyAlong.map_map ℤ Subtype.val continuous_subtype_val
        Subtype.val_injective Subtype.val continuous_subtype_val Subtype.val_injective x n
        α).symm.trans ((congrArg _ hα).trans (hν x.1)))
  have htgt := preservesOrientationAt_map_eq (h x.1.1) isOpen_univ x.2 hf.continuousOn
    (fun y _ e => hfi e) _ hsrc
  have key := (homologyAlong.map_map ℤ w hw hwi (fun y : ↥(univ : Set _) => f y.1)
    (hf.comp continuous_subtype_val) (hfi.comp Subtype.val_injective) x n α).symm.trans htgt
  exact (homologyAlong.map_map ℤ g hg hgi Subtype.val continuous_subtype_val Subtype.val_injective
    x n α).trans (key.trans (hν' (g x)).symm)

variable [NeZero n] {ν ν₁ : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))}

/-- **Value.** The reflection carries an orientation to its negative. -/
theorem preservesOrientationAt_reflect (hν : ∀ x, (ν₁.toFun x).val = -(ν.toFun x).val)
    (x : EuclideanSpace ℝ (Fin n)) : PreservesOrientationAt ν ν₁ (reflect n) x := by
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ
    (Subtype.val : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n))
    isOpen_univ.isOpenEmbedding_subtypeVal ⟨x, mem_univ x⟩ n).2 (ν.toFun x).val
  refine ⟨univ, isOpen_univ, mem_univ x, (continuous_reflect n).continuousOn,
    fun y _ e => reflect_injective n e, α, hα, ?_⟩
  rw [hν]
  exact ((homologyAlong.map_map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
    (reflect n) (continuous_reflect n) (reflect_injective n) ⟨x, mem_univ x⟩ n α).symm.trans
      (congrArg _ hα)).trans (ν.map_reflect x)

/-- **Non-example.** The reflection does not preserve an orientation. -/
theorem not_preservesOrientationAt_reflect (x : EuclideanSpace ℝ (Fin n)) :
    ¬ PreservesOrientationAt ν ν (reflect n) x := by
  intro h
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ
    (Subtype.val : ↥(univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n))
    isOpen_univ.isOpenEmbedding_subtypeVal ⟨x, mem_univ x⟩ n).2 (ν.toFun x).val
  have h1 := preservesOrientationAt_map_eq h isOpen_univ (mem_univ x)
    (continuous_reflect n).continuousOn (fun y _ e => reflect_injective n e) α hα
  have h2 := ((homologyAlong.map_map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
    (reflect n) (continuous_reflect n) (reflect_injective n) ⟨x, mem_univ x⟩ n α).symm.trans
      (congrArg _ hα)).trans (ν.map_reflect x)
  exact neg_localOrientation_int_ne (OpenPartialHomeomorph.refl _) (mem_univ _)
    (ν.toFun (reflect n x)) (h2.symm.trans h1)

/-- **Non-example.** A constant map preserves orientation nowhere in positive dimension. -/
theorem not_preservesOrientationAt_const (x y : EuclideanSpace ℝ (Fin n)) :
    ¬ PreservesOrientationAt ν ν₁ (fun _ => y) x := by
  rintro ⟨U, hU, hx, -, hne, -⟩
  have h : U = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun z hz => hne z hz rfl⟩
  exact not_isOpen_singleton x (h ▸ hU)

end Euclidean

/-- **Example.** A point has exactly one fundamental class for each of its orientations. -/
theorem existsUnique_isFundamentalClass_point {n : ℕ} {M : Type} [TopologicalSpace M] [Unique M]
    (o : ROrientation ℤ n M) : ∃! z, IsFundamentalClass o z := by
  have : IsEmpty ↥(({default}ᶜ : Set M)) := ⟨fun y => y.2 (Subsingleton.elim _ _)⟩
  let e : TopCat.of M ≅ TopCat.of (univ : Set M) :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ M).symm
  let F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))
  have hb := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
    (subset_univ ({default}ᶜ : Set M)) n).comp (ConcreteCategory.bijective_of_isIso (F.map e.hom))
  obtain ⟨z, hz⟩ := hb.2 (o.toFun default).val
  refine ⟨z, fun x => ?_, fun z' h => hb.1 ((h default).trans hz.symm)⟩
  obtain rfl := Subsingleton.elim x default
  exact hz

/-- **Example.** The circle `ℝ / ℤ`, oriented by its loop from `0` to `1`: the class of this
loop is a fundamental class and the only one, its negative and its double are none, and the
negative is the fundamental class of the reversed orientation. -/
theorem exists_isFundamentalClass_circle :
    ∃ (o : ROrientation ℤ 1 UnitAddCircle) (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
      IsFundamentalClass o z ∧ (∀ w, IsFundamentalClass o w → w = z) ∧
        ¬ IsFundamentalClass o (-z) ∧ ¬ IsFundamentalClass o (z + z) ∧
        IsFundamentalClass (reverseOrientation o) (-z) := by
  let c := circleChain ℤ ![(0 : ℝ), 1]
  let cl (B : Set UnitAddCircle) := cycleClass ℤ
    (relativeChainComplex ℤ (univ : Set UnitAddCircle) B (subset_univ _)) 1
    (((toRelativeChainComplex ℤ (univ : Set UnitAddCircle) B (subset_univ _)).f 1).hom c)
  have hcl (B B' : Set UnitAddCircle) (hB : MapsTo (ContinuousMap.id UnitAddCircle) B B') :
      (relativeHomology.map ℤ (ContinuousMap.id UnitAddCircle) (subset_univ B) (subset_univ B')
        (mapsTo_univ _ _) hB 1).hom (cl B) = cl B' := by
    refine (relativeHomology.map_cycleClass ℤ (subset_univ B) 1 _ (subset_univ _) _ hB _
      (isCycle_toRelativeChainComplex_circleChain_one ℤ B (a := 0) (b := 1) (m := 1)
        (by norm_num))).trans ?_
    have e : ((singularChainMap ℤ (restrictPair (ContinuousMap.id UnitAddCircle)
        (mapsTo_univ _ _ : MapsTo (ContinuousMap.id UnitAddCircle) univ univ))).f 1).hom c = c := by
      simp only [c, circleChain]
      rw [singularChainComplexB.map_ofSimplex]
      rfl
    exact congrArg (fun d => cycleClass ℤ _ 1 (((toRelativeChainComplex ℤ _ B' _).f 1).hom d)) e
  let o : ROrientation ℤ 1 UnitAddCircle := ⟨fun x => ⟨cl {x}ᶜ, span_cycleClass_circleChain ℤ x⟩,
    fun x => ⟨univ, isOpen_univ, mem_univ x, cl univᶜ, fun y _ => by
      exact (congrArg (fun a => Submodule.span ℤ {a}) (hcl _ _ _)).trans
        (span_cycleClass_circleChain ℤ y), fun y _ => hcl _ _ _⟩⟩
  let e : TopCat.of UnitAddCircle ≅ TopCat.of (univ : Set UnitAddCircle) :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ UnitAddCircle).symm
  let F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))
  have hF := ConcreteCategory.bijective_of_isIso (F.map e.hom)
  obtain ⟨z, hz⟩ := hF.2 (cycleClass ℤ (singularChainComplexB ℤ (univ : Set UnitAddCircle)) 1 c)
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ (univ : Set UnitAddCircle)) 1 c :=
    isCycle_circleChain_one ℤ (a := 0) (b := 1) (m := 1) (by norm_num)
  have h : IsFundamentalClass o z := fun x =>
    (congrArg _ hz).trans (relativeHomology.fromAbsolute_cycleClass ℤ _ _ (subset_univ _) 1 c hcyc)
  have hne (x : UnitAddCircle) : (-(o.toFun x).val) ≠ (o.toFun x).val := by
    obtain ⟨Ψ, hΨ⟩ := isClosedManifold_unitAddCircle.exists_chart x
    exact neg_localOrientation_int_ne Ψ hΨ (o.toFun x)
  have hneg := isFundamentalClass_neg (o₁ := reverseOrientation o) (fun _ => rfl) h
  refine ⟨o, z, h, fun w hw => sub_eq_zero.1 (hF.1 (Eq.trans ?_ (map_zero (F.map e.hom).hom).symm)),
    fun hn => hne 0 ((hneg 0).symm.trans (hn 0)), fun hd => ?_, hneg⟩
  · refine eq_zero_of_forall_fromAbsolute_compl_singleton_eq_zero ℤ
      (fun y => exists_halfSpace_embedding
        (isClosedManifold_iff_isTopologicalManifold.1 isClosedManifold_unitAddCircle).1 y) _
      fun y => ?_
    erw [map_sub, map_sub]
    exact sub_eq_zero.2 ((hw y).trans (h y).symm)
  · have h0 := hd 0
    erw [map_add, map_add, h 0] at h0
    exact hne 0 (by rw [add_eq_right.1 h0, neg_zero])

end Export.Manifold
