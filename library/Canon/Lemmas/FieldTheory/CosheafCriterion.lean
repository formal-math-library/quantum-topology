/-
Complexes of subgroups of one group whose Čech complexes are exact form a cosheaf.
-/
import Canon.Lemmas.FieldTheory.WeissDescentCriterion
import Canon.Lemmas.FurtherNotions.CompletedDescent.Transport

/-!
# A criterion for cosheaves of complexes

Let the elements of degree `q` on an open `U` form a subgroup of one group, with degrees bounded
above.  If for each Weiss cover the augmented Čech complex of the elements of each degree is exact,
the complexes form a cosheaf for Weiss covers in the derived sense.

## Main results

* `WeissDescent.isCosheaf_of_exact`: the criterion.
-/

open TopologicalSpace

universe u w

namespace WeissDescent

/-- **A criterion for cosheaves.**  Complexes of subgroups of one group, with degrees bounded above,
form a cosheaf for Weiss covers when for every Weiss cover the augmented Čech complexes of the
elements of one degree are exact. -/
theorem isCosheaf_of_exact {X : Type w} [TopologicalSpace X] {A : Type u} [AddCommGroup A]
    {T : Opens X → ℤ → AddSubgroup A} {d : A → A}
    (hT : ∀ U, IsComplexOn (fun q => (T U q : Set A)) fun _ => d)
    (hmono : ∀ {U V}, U ≤ V → ∀ q, T U q ≤ T V q) (hbound : ∃ N : ℤ, ∀ U q, N < q → T U q = ⊥)
    (hexact : ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X), U.IsWeissCover V → ∀ q,
      (∀ (p : ℕ) (f : Cech.Chain ι A (p + 1)), (∀ J, f J ∈ T (⨅ i, V (J i)) q) →
        Cech.boundary ℤ p f = 0 → ∃ g : Cech.Chain ι A (p + 2),
          (∀ J, g J ∈ T (⨅ i, V (J i)) q) ∧ Cech.boundary ℤ (p + 1) g = f) ∧
      (∀ f : Cech.Chain ι A 0, (∀ J, f J ∈ T (⨅ i, V (J i)) q) →
        Cech.augmentation ℤ f = 0 → ∃ g : Cech.Chain ι A 1,
          (∀ J, g J ∈ T (⨅ i, V (J i)) q) ∧ Cech.boundary ℤ 0 g = f) ∧
      ∀ y ∈ T U q, ∃ g : Cech.Chain ι A 0,
        (∀ J, g J ∈ T (⨅ i, V (J i)) q) ∧ Cech.augmentation ℤ g = y) :
    IsCosheaf (fun U q => (T U q : Set A)) d := by
  have h : IsCosheaf (fun U q => {x : Unit → A | x () ∈ T U q}) fun x _ => d (x ()) :=
    (SeriesDescent.isCosheaf_iff (P := fun _ : Unit => A) (s := Finset.univ)
      fun _ _ _ _ a ha => absurd (Finset.mem_univ a) ha).2
      (satisfiesSeriesDescent_of_exact (P := fun _ : Unit => A) (T := fun U q _ => T U q)
        (dep := fun _ => Finset.univ)
        { mono := fun h q _ => hmono h q
          bound := fun _ => hbound
          d_mem := fun U q x hx _ => (hT U).d_mem q _ (hx ())
          d_add := fun U q x y hx hy => funext fun _ => (hT U).map_add (hx ()) (hy ())
          d_congr := fun _ _ _ _ _ _ _ h => congrArg d (h () (Finset.mem_univ _))
          d_d := fun U q x hx => funext fun _ => (hT U).d_d q _ (hx ()) }
        (fun _ _ _ => ⟨fun hx _ => hx, fun hx => hx ()⟩) fun U ι V hV q _ => hexact U ι V hV q)
  intro U ι V hV
  let E : (Unit → A) ≃+ A := AddEquiv.piUnique fun _ => A
  let t : CechFamily (Unit → A) ι →+ CechFamily A ι := AddMonoidHom.mk' (fun c p i => E (c p i))
    fun c c' => funext fun p => funext fun i => map_add E (c p i) (c' p i)
  have hsum (f : ι → Unit → A) : (∑ᶠ j, f j) () = ∑ᶠ j, f j () := E.map_finsum f
  refine (h U ι V hV).map_isComplexIso (t := fun _ => t) (s := fun _ => E)
    { (h U ι V hV).source with
      bijOn := fun m => ⟨fun c hc => ⟨hc.1, hc.2.subset fun σ hσ h0 => hσ (congrArg E h0)⟩,
        fun c _ c' _ hcc => funext fun p => funext fun i => E.injective
          (congrFun (congrFun hcc p) i), fun c hc => ⟨fun p i _ => c p i, ⟨hc.1,
            hc.2.subset fun σ hσ h0 => hσ (funext fun _ => h0)⟩, rfl⟩⟩
      map_d := fun m c hc => funext fun p => funext fun i => ?_ }
    { (h U ι V hV).target with
      bijOn := fun m => ⟨fun x hx => hx, E.injective.injOn, fun x hx => ⟨fun _ => x, hx, rfl⟩⟩
      map_d := fun _ _ _ => rfl }
    fun m c hc => hsum fun j => c 0 fun _ => j
  show cechDifferential (fun x _ => d (x ())) m c p i () = cechDifferential d m (t c) p i
  simp only [cechDifferential, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hsum]
  rfl

end WeissDescent
