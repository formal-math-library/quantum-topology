/-
Operations on subquotients commute.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# Operations on subquotients commute

Pullback of subquotients is functorial and commutes with restriction to closed subschemes and with
tensor products, and a tensor product of restrictions is the restriction to the intersection.  As
data these are equalities, so the sheaves agree.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Subquotient.pullback_pullback`
* `AlgebraicGeometry.GradedRingDiagram.Subquotient.restrictTo_pullback`
* `AlgebraicGeometry.GradedRingDiagram.Subquotient.pullback_tensor`
* `AlgebraicGeometry.GradedRingDiagram.Subquotient.restrictTo_tensor_restrictTo`
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram R}

/-- A product of ideals with the parts of pure weight of their elements has them. -/
theorem HasComponents.mul {U : P} {I J : Ideal (X.ring U)} (hI : HasComponents I)
    (hJ : HasComponents J) : HasComponents (I * J) := fun x hx => by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    intro d
    rw [← sum_coeff_coaction (X := X) a, Finset.sum_mul, map_sum,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun e _ => ?_
    rw [coeff_coaction_mul (LaurentCoaction.coeff_mem_piece (X.isCoaction U) a e)]
    exact Ideal.mul_mem_mul (hI a ha e) (hJ b hb _)
  | add a _ b _ ha hb =>
    intro d
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (ha d) (hb d)

/-- The ideals of a pulled back closed subscheme are kept by restriction. -/
theorem Map.res_mem_map (f : Map X Y) {I : ∀ U, Ideal (Y.ring U)}
    (hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, Y.res h x ∈ I V) {U V : P} (h : U ≤ V) :
    ∀ x ∈ (I (f.base U)).map (f.app U).toRingHom,
      X.res h x ∈ (I (f.base V)).map (f.app V).toRingHom := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    show X.res h (f.app U y) ∈ _
    rw [f.natural]
    exact Ideal.mem_map_of_mem _ (hI _ y hy)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

namespace Subquotient

variable {ι κ : Type}

/-- Subquotients with the same weights and submodules are equal. -/
theorem eq_of_num_den {S T : X.Subquotient ι} (he : S.exp = T.exp) (hn : ∀ U, S.num U = T.num U)
    (hd : ∀ U, S.den U = T.den U) : S = T :=
  Prod.ext he (Subtype.ext (Prod.ext (funext hn) (funext hd)))

/-- Equal ideals give equal restrictions. -/
theorem restrictTo_congr (S : X.Subquotient ι) {I J : ∀ U, Ideal (X.ring U)}
    {hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V}
    {hJ : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ J U, X.res h x ∈ J V} (h : ∀ U, I U = J U) :
    S.restrictTo I hI = S.restrictTo J hJ :=
  eq_of_num_den rfl (fun _ => rfl) fun U => by
    show S.den U ⊔ I U • S.num U = S.den U ⊔ J U • S.num U
    rw [h U]

/-- The span of the images of a span is that of the images. -/
theorem span_image_span {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Set (ι → A)) :
    Submodule.span B ((f ∘ ·) '' (Submodule.span A M : Set (ι → A))) =
      Submodule.span B ((f ∘ ·) '' M) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono
    Submodule.subset_span))
  rintro _ ⟨v, hv, rfl⟩
  show f ∘ v ∈ Submodule.span B _
  induction hv using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span ⟨v, hv, rfl⟩
  | zero =>
    rw [show f ∘ (0 : ι → A) = 0 from funext fun _ => map_zero f]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show f ∘ (a + b) = f ∘ a + f ∘ b from funext fun _ => map_add f _ _]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [show f ∘ (r • a) = f r • (f ∘ a) from funext fun _ => map_mul f _ _]
    exact Submodule.smul_mem _ _ ha

/-- The span of the image of a sum is the sum of those of the images. -/
theorem span_image_sup {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M N : Submodule A (ι → A)) :
    Submodule.span B ((f ∘ ·) '' ((M ⊔ N : Submodule A (ι → A)) : Set (ι → A))) =
      Submodule.span B ((f ∘ ·) '' (M : Set (ι → A))) ⊔
        Submodule.span B ((f ∘ ·) '' (N : Set (ι → A))) := by
  rw [← Submodule.span_union, ← Set.image_union,
    show M ⊔ N = Submodule.span A ((M : Set (ι → A)) ∪ (N : Set (ι → A))) by
      rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]]
  exact span_image_span f _

/-- **Pullback is functorial.** -/
theorem pullback_pullback (f : Map X Y) (g : Map Y Z) (S : Z.Subquotient ι) :
    (S.pullbackSpan g).pullbackSpan f = S.pullbackSpan (f.comp g) := by
  have key (U : P) (M : Submodule (Z.ring (g.base (f.base U))) (ι → Z.ring (g.base (f.base U)))) :
      Submodule.span (X.ring U) ((f.app U ∘ ·) ''
        (Submodule.span (Y.ring (f.base U)) ((g.app (f.base U) ∘ ·) ''
          (M : Set (ι → Z.ring (g.base (f.base U))))) : Set (ι → Y.ring (f.base U)))) =
      Submodule.span (X.ring U) (((f.comp g).app U ∘ ·) ''
          (M : Set (ι → Z.ring (g.base (f.base U))))) := by
    refine (span_image_span (f.app U).toRingHom _).trans (congrArg (Submodule.span (X.ring U)) ?_)
    rw [Set.image_image]
    rfl
  exact eq_of_num_den rfl (fun U => key U _) fun U => key U _

/-- **Restriction to closed subschemes pulls back.** -/
theorem restrictTo_pullback (f : Map X Y) (S : Y.Subquotient ι) (I : ∀ U, Ideal (Y.ring U))
    (hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, Y.res h x ∈ I V) :
    (S.restrictTo I hI).pullbackSpan f = (S.pullbackSpan f).restrictTo
      (fun U => (I (f.base U)).map (f.app U).toRingHom) (f.res_mem_map hI) := by
  refine eq_of_num_den rfl (fun _ => rfl) fun U => le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    show f.app U ∘ (a + b) ∈ _
    rw [show f.app U ∘ (a + b) = f.app U ∘ a + f.app U ∘ b from funext fun _ => map_add _ _ _]
    refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨a, ha, rfl⟩))
      (Submodule.mem_sup_right ?_)
    refine Submodule.smul_induction_on hb (fun r hr u hu => ?_) fun x y hx hy => ?_
    · rw [show f.app U ∘ (r • u) = f.app U r • (f.app U ∘ u) from funext fun _ => map_mul _ _ _]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr)
        (Submodule.subset_span ⟨u, hu, rfl⟩)
    · rw [show f.app U ∘ (x + y) = f.app U ∘ x + f.app U ∘ y from funext fun _ => map_add _ _ _]
      exact add_mem hx hy
  · refine sup_le (Submodule.span_mono (Set.image_mono fun v hv => Submodule.mem_sup_left hv)) ?_
    show (I (f.base U)).map (f.app U).toRingHom • Submodule.span (X.ring U) _ ≤ _
    rw [show (I (f.base U)).map (f.app U).toRingHom =
      Ideal.span ((f.app U).toRingHom '' (I (f.base U) : Set _)) from rfl]
    refine Submodule.smul_le.2 fun r hr u hu => ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, rfl⟩ := hu
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨a, ha, rfl⟩ := hr
        exact Submodule.subset_span ⟨a • v, Submodule.mem_sup_right
          (Submodule.smul_mem_smul ha hv), funext fun _ => map_mul _ _ _⟩
      | zero => rw [zero_smul]; exact zero_mem _
      | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
      | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ _ ha
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ _ ha

/-- Products of spans are spanned by the products. -/
theorem productSubmodule_span {A : Type} [CommRing A] (M : Set (ι → A)) (N : Set (κ → A)) :
    productSubmodule (Submodule.span A M) (Submodule.span A N) =
      Submodule.span A {u | ∃ v ∈ M, ∃ w ∈ N, u = fun p => v p.1 * w p.2} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      induction hw using Submodule.span_induction with
      | mem w hw => exact Submodule.subset_span ⟨v, hv, w, hw, rfl⟩
      | zero =>
        rw [show (fun p : ι × κ => v p.1 * (0 : κ → A) p.2) = 0 from funext fun _ => mul_zero _]
        exact zero_mem _
      | add a b _ _ ha hb =>
        rw [show (fun p : ι × κ => v p.1 * (a + b) p.2) =
          (fun p => v p.1 * a p.2) + fun p => v p.1 * b p.2 from funext fun _ => mul_add _ _ _]
        exact add_mem ha hb
      | smul c a _ ha =>
        rw [show (fun p : ι × κ => v p.1 * (c • a) p.2) = c • fun p => v p.1 * a p.2 from
          funext fun _ => mul_left_comm _ _ _]
        exact Submodule.smul_mem _ _ ha
    | zero =>
      rw [show (fun p : ι × κ => (0 : ι → A) p.1 * w p.2) = 0 from funext fun _ => zero_mul _]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [show (fun p : ι × κ => (a + b) p.1 * w p.2) =
        (fun p => a p.1 * w p.2) + fun p => b p.1 * w p.2 from funext fun _ => add_mul _ _ _]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [show (fun p : ι × κ => (c • a) p.1 * w p.2) = c • fun p => a p.1 * w p.2 from
        funext fun _ => mul_assoc _ _ _]
      exact Submodule.smul_mem _ _ ha
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨v, Submodule.subset_span hv, w, Submodule.subset_span hw, rfl⟩

/-- **Pullback commutes with tensor products.** -/
theorem pullback_tensor (f : Map X Y) (S : Y.Subquotient ι) (T : Y.Subquotient κ) :
    (S.pullbackSpan f).tensorSpan (T.pullbackSpan f) = (S.tensorSpan T).pullbackSpan f := by
  have key (U : P) (M : Submodule (Y.ring (f.base U)) (ι → Y.ring (f.base U)))
      (N : Submodule (Y.ring (f.base U)) (κ → Y.ring (f.base U))) :
      productSubmodule (Submodule.span (X.ring U) ((f.app U ∘ ·) '' (M : Set _)))
          (Submodule.span (X.ring U) ((f.app U ∘ ·) '' (N : Set _))) =
        Submodule.span (X.ring U) ((f.app U ∘ ·) ''
          (productSubmodule M N : Set (ι × κ → Y.ring (f.base U)))) := by
    refine ((productSubmodule_span _ _).trans (congrArg (Submodule.span (X.ring U)) ?_)).trans
      (span_image_span (f.app U).toRingHom _).symm
    ext u
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, w, hw, rfl⟩, funext fun p => map_mul _ _ _⟩
    · rintro ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, funext fun p => map_mul _ _ _⟩
  refine eq_of_num_den rfl (fun U => key U _ _) fun U => ?_
  exact (congrArg₂ (· ⊔ ·) (key U (S.den (f.base U)) (T.num (f.base U)))
    (key U (S.num (f.base U)) (T.den (f.base U)))).trans
      (span_image_sup (f.app U).toRingHom _ _).symm

/-- Products distribute over sums and scalar multiples on either side. -/
theorem productSubmodule_sup_smul {A : Type} [CommRing A] (I : Ideal A)
    (D M : Submodule A (ι → A)) (N : Submodule A (κ → A)) :
    productSubmodule (D ⊔ I • M) N = productSubmodule D N ⊔ I • productSubmodule M N ∧
      productSubmodule N (D ⊔ I • M) = productSubmodule N D ⊔ I • productSubmodule N M := by
  refine ⟨le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ ?_),
    le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ ?_)⟩
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [show (fun p : ι × κ => (a + b) p.1 * w p.2) =
      (fun p => a p.1 * w p.2) + fun p => b p.1 * w p.2 from funext fun _ => add_mul _ _ _]
    refine Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, w, hw, rfl⟩) ?_
    refine Submodule.smul_induction_on hb (fun r hr u hu => ?_) fun x y hx hy => ?_
    · rw [show (fun p : ι × κ => (r • u) p.1 * w p.2) = r • fun p => u p.1 * w p.2 from
        funext fun _ => mul_assoc _ _ _]
      exact Submodule.smul_mem_smul hr (Submodule.subset_span ⟨u, hu, w, hw, rfl⟩)
    · rw [show (fun p : ι × κ => (x + y) p.1 * w p.2) =
        (fun p => x p.1 * w p.2) + fun p => y p.1 * w p.2 from funext fun _ => add_mul _ _ _]
      exact add_mem hx hy
  · exact Submodule.span_mono fun u ⟨v, hv, w, hw, e⟩ => ⟨v, Submodule.mem_sup_left hv, w, hw, e⟩
  · refine Submodule.smul_le.2 fun r hr u hu => ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, w, hw, rfl⟩ := hu
      exact Submodule.subset_span ⟨r • v, Submodule.mem_sup_right (Submodule.smul_mem_smul hr hv),
        w, hw, funext fun _ => (mul_assoc _ _ _).symm⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ _ ha
  · rintro _ ⟨w, hw, v, hv, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [show (fun p : κ × ι => w p.1 * (a + b) p.2) =
      (fun p => w p.1 * a p.2) + fun p => w p.1 * b p.2 from funext fun _ => mul_add _ _ _]
    refine Submodule.add_mem_sup (Submodule.subset_span ⟨w, hw, a, ha, rfl⟩) ?_
    refine Submodule.smul_induction_on hb (fun r hr u hu => ?_) fun x y hx hy => ?_
    · rw [show (fun p : κ × ι => w p.1 * (r • u) p.2) = r • fun p => w p.1 * u p.2 from
        funext fun _ => mul_left_comm _ _ _]
      exact Submodule.smul_mem_smul hr (Submodule.subset_span ⟨w, hw, u, hu, rfl⟩)
    · rw [show (fun p : κ × ι => w p.1 * (x + y) p.2) =
        (fun p => w p.1 * x p.2) + fun p => w p.1 * y p.2 from funext fun _ => mul_add _ _ _]
      exact add_mem hx hy
  · exact Submodule.span_mono fun u ⟨w, hw, v, hv, e⟩ => ⟨w, hw, v, Submodule.mem_sup_left hv, e⟩
  · refine Submodule.smul_le.2 fun r hr u hu => ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, v, hv, rfl⟩ := hu
      exact Submodule.subset_span ⟨w, hw, r • v,
        Submodule.mem_sup_right (Submodule.smul_mem_smul hr hv),
        funext fun _ => (mul_left_comm _ _ _).symm⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ _ ha

/-- **A tensor product of restrictions** is the restriction to the intersection. -/
theorem restrictTo_tensor_restrictTo (S : X.Subquotient ι) (T : X.Subquotient κ)
    {I J : ∀ U, Ideal (X.ring U)} {hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V}
    {hJ : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ J U, X.res h x ∈ J V}
    {hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U ⊔ J U, X.res h x ∈ I V ⊔ J V} :
    (S.restrictTo I hI).tensorSpan (T.restrictTo J hJ) =
      (S.tensorSpan T).restrictTo (fun U => I U ⊔ J U) hK := by
  refine eq_of_num_den rfl (fun _ => rfl) fun U => ?_
  show productSubmodule (S.den U ⊔ I U • S.num U) (T.num U) ⊔
      productSubmodule (S.num U) (T.den U ⊔ J U • T.num U) =
    (productSubmodule (S.den U) (T.num U) ⊔ productSubmodule (S.num U) (T.den U)) ⊔
      (I U ⊔ J U) • productSubmodule (S.num U) (T.num U)
  rw [(productSubmodule_sup_smul (I U) _ _ _).1, (productSubmodule_sup_smul (J U) _ _ _).2,
    Submodule.sup_smul]
  exact sup_sup_sup_comm _ _ _ _

end Subquotient

end AlgebraicGeometry.GradedRingDiagram

end
