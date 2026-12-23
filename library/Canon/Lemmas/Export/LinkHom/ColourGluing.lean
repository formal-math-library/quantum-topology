/-
The gluing law of the values between colourings, and their invariance under the local relations.
-/
import Canon.Export.LinkHom.ColourValue
import Canon.Lemmas.BarNatan.KhovanovMatrix
import Mathlib.Tactic.LinearCombination

/-!
# Gluing of colour values

Lee's colours diagonalise the deformed theory: a colouring of all the loops of a stack of two
cobordisms contributes exactly when it is constant on each glued component, and then by the
Euler characteristics, which add.  So values multiply like matrices, and the relations `S`, `T`
and `4Tu` preserve them.

## Main results

* `Export.cobordismValue_comp`, `Export.cobordismValue_id`: functoriality of the values;
* `Export.colourValue_congr`: the value depends only on the class modulo the local relations.
-/

open CategoryTheory Finset

namespace Export

open BarNatan Cobordism

variable {O O' O'' : Smoothing 0}

/-- The weights of a colour multiply when the Euler characteristics add. -/
theorem colourPower_sum {ι : Type*} (b : Bool) (s : Finset ι) (e : ι → ℤ) :
    colourPower b (∑ i ∈ s, e i) = ∏ i ∈ s, colourPower b (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases b <;> simp [colourPower]
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, ← ih]
    cases b <;> simp [colourPower, zpow_add]

/-- The colours of the ports of a stack. -/
def stackColour (x : O.Loop → Bool) (y : O'.Loop → Bool) (z : O''.Loop → Bool) :
    Mid O O' O'' → Bool :=
  Sum.elim Fin.elim0 (Sum.elim x (Sum.elim y z))

/-- The colours of the ports of a cobordism. -/
def portColour (x : O.Loop → Bool) (y : O'.Loop → Bool) : Port O O' → Bool :=
  Sum.elim Fin.elim0 (Sum.elim x y)

/-- The lower cobordism has the colours of the stack. -/
theorem stackColour_lowPort (x : O.Loop → Bool) (y : O'.Loop → Bool) (z : O''.Loop → Bool)
    (p : Port O O') : stackColour x y z (lowPort O'' p) = portColour x y p := by
  rcases p with i | l | l
  exacts [i.elim0, rfl, rfl]

/-- The upper cobordism has the colours of the stack. -/
theorem stackColour_upPort (x : O.Loop → Bool) (y : O'.Loop → Bool) (z : O''.Loop → Bool)
    (p : Port O' O'') : stackColour x y z (upPort O p) = portColour y z p := by
  rcases p with i | l | l
  exacts [i.elim0, rfl, rfl]

/-- The composite has the colours of the stack. -/
theorem stackColour_keepPort (x : O.Loop → Bool) (y : O'.Loop → Bool) (z : O''.Loop → Bool)
    (p : Port O O'') : stackColour x y z (keepPort O' p) = portColour x z p := by
  rcases p with i | l | l
  exacts [i.elim0, rfl, rfl]

/-- The factor of a set of ports of weight `w`: the sum of the weights of the colours that all of
them have. -/
def componentValue {α : Type*} (col : α → Bool) (w : ℤ) (K : Finset α) : GaussianInt :=
  ∑ b : Bool, if ∀ p ∈ K, col p = b then colourPower b w else 0

/-- A component with one colour counts the weight of this colour. -/
theorem componentValue_eq {α : Type*} {col : α → Bool} {K : Finset α} {p : α} {b : Bool}
    (hp : p ∈ K) (h : ∀ q ∈ K, col q = b) (w : ℤ) : componentValue col w K = colourPower b w := by
  rw [componentValue, Finset.sum_eq_single b, if_pos h]
  · exact fun b' _ hb' => if_neg fun h' => hb' ((h' p hp).symm.trans (h p hp))
  · exact fun hb => absurd (mem_univ b) hb

/-- A component with two colours counts zero. -/
theorem componentValue_eq_zero {α : Type*} {col : α → Bool} {K : Finset α} {p q : α}
    (hp : p ∈ K) (hq : q ∈ K) (h : col p ≠ col q) (w : ℤ) : componentValue col w K = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h' => h ((h' p hp).trans (h' q hq).symm)

/-- The value of a cobordism as a product of the factors of its components. -/
theorem cobordismValue_eq (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') :
    cobordismValue x y C =
      (∏ K ∈ univ.image C.cls,
        componentValue (portColour x y) (partWeight O O' (K.sup C.genus) K) K) *
        (C.closed.map fun g : ℕ => 1 + colourPower true (2 - 2 * (g : ℤ))).prod := by
  unfold cobordismValue componentValue portColour
  congr 1
  refine prod_congr rfl fun K _ => sum_congr rfl fun b _ => ?_
  by_cases h : ∀ p ∈ K, Sum.elim Fin.elim0 (Sum.elim x y) p = b
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

section Glue

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The factor of a piece of a stack of coloured cobordisms. -/
def pieceColourValue (x : O.Loop → Bool) (y : O'.Loop → Bool) (z : O''.Loop → Bool) :
    Piece O O' O'' → GaussianInt
  | Sum.inl r => componentValue (portColour x y) (partWeight O O' (r.sup C.genus) r) r
  | Sum.inr r => componentValue (portColour y z) (partWeight O' O'' (r.sup C'.genus) r) r

/-- The weight of a piece of a stack. -/
def pieceWeight : Piece O O' O'' → ℤ
  | Sum.inl r => partWeight O O' (r.sup C.genus) r
  | Sum.inr r => partWeight O' O'' (r.sup C'.genus) r

/-- A colouring that is not constant on a glued component kills one of the pieces. -/
theorem prod_pieceColourValue_eq_zero (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (z : O''.Loop → Bool) {u v : Mid O O' O''} (huv : (C.glue C').r u v)
    (h : stackColour x y z u ≠ stackColour x y z v) :
    ∏ p ∈ C.pieces C', pieceColourValue C C' x y z p = 0 := by
  by_contra hprod
  have hne := Finset.prod_ne_zero_iff.1 hprod
  refine h ?_
  change Relation.EqvGen (C.glueAdj C') u v at huv
  clear h
  induction huv with
  | rel u v huv =>
    rcases huv with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq, stackColour_lowPort,
        stackColour_lowPort]
      by_contra hcol
      exact hne (Sum.inl (C.cls p)) (inl_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)))
        (componentValue_eq_zero (mem_filter.2 ⟨mem_univ _, C.rel.refl p⟩)
          (mem_filter.2 ⟨mem_univ _, hpq⟩) hcol _)
    · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq, stackColour_upPort,
        stackColour_upPort]
      by_contra hcol
      exact hne (Sum.inr (C'.cls p)) (inr_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)))
        (componentValue_eq_zero (mem_filter.2 ⟨mem_univ _, C'.rel.refl p⟩)
          (mem_filter.2 ⟨mem_univ _, hpq⟩) hcol _)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The glued component that a class of ports of the stack stands for. -/
def glueComponent : Quotient (C.glue C') → Finset (Mid O O' O'') :=
  Quotient.lift (C.glueCls C') fun _ _ h => (C.glueCls_eq_iff C').2 h

/-- The classes of ports are the glued components. -/
theorem glueComponent_injective : Function.Injective (glueComponent C C') := by
  intro q q' h
  induction q using Quotient.inductionOn with | _ u =>
  induction q' using Quotient.inductionOn with | _ v =>
  exact Quotient.sound ((C.glueCls_eq_iff C').1 h)

/-- The glued components are those of the classes. -/
theorem image_glueCls [Fintype (Quotient (C.glue C'))] :
    univ.image (C.glueCls C') = univ.image (glueComponent C C') := by
  ext K
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨u, hu⟩ => ⟨Quotient.mk _ u, hu⟩,
    fun ⟨q, hq⟩ => Quotient.inductionOn q (fun u hu => ⟨u, hu⟩) hq⟩

/-- A colouring constant on the glued components gives each the weight of its colour. -/
theorem prod_pieceColourValue_eq [Fintype (Quotient (C.glue C'))] (x : O.Loop → Bool)
    (y : O'.Loop → Bool) (z : O''.Loop → Bool) (β : Quotient (C.glue C') → Bool)
    (hβ : ∀ u, β (Quotient.mk _ u) = stackColour x y z u) :
    ∏ p ∈ C.pieces C', pieceColourValue C C' x y z p =
      ∏ q, colourPower (β q) (C.glueWeight C' (glueComponent C C' q)) := by
  rw [← prod_fiberwise_of_maps_to (g := C.pieceLabel C')
    (t := univ.image (C.glueCls C'))
    (fun p hp => C.image_pieceLabel C' ▸ mem_image_of_mem _ hp), image_glueCls,
    prod_image fun q _ q' _ h => glueComponent_injective C C' h]
  refine prod_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with | _ u =>
  have hw : C.glueWeight C' (C.glueCls C' u) =
      ∑ p ∈ C.pieces C' with C.pieceLabel C' p = C.glueCls C' u, pieceWeight C C' p := by
    rw [C.filter_pieces C' u, sum_disjSum]
    rfl
  show _ = colourPower _ (C.glueWeight C' (C.glueCls C' u))
  rw [hw, colourPower_sum]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp, hlabel⟩ := mem_filter.1 hp
  rcases mem_disjSum.1 hp with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    change C.pieceLabel C' (Sum.inl (C.cls a)) = C.glueCls C' u at hlabel
    rw [C.pieceLabel_inl_cls, glueCls_eq_iff] at hlabel
    refine componentValue_eq (mem_filter.2 ⟨mem_univ _, C.rel.refl a⟩) (fun b hb => ?_) _
    rw [← stackColour_lowPort x y z, ← hβ]
    refine congrArg β (Quotient.sound ?_)
    exact (C.glue C').trans ((C.glue C').symm (C.glue_lowPort C' (mem_filter.1 hb).2)) hlabel
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hr
    change C.pieceLabel C' (Sum.inr (C'.cls a)) = C.glueCls C' u at hlabel
    rw [C.pieceLabel_inr_cls, glueCls_eq_iff] at hlabel
    refine componentValue_eq (mem_filter.2 ⟨mem_univ _, C'.rel.refl a⟩) (fun b hb => ?_) _
    rw [← stackColour_upPort x y z, ← hβ]
    refine congrArg β (Quotient.sound ?_)
    exact (C.glue C').trans ((C.glue C').symm (C.glue_upPort C' (mem_filter.1 hb).2)) hlabel

/-- The sum over the colours in the middle, as a product over the glued components. -/
theorem sum_prod_pieceColourValue (x : O.Loop → Bool) (z : O''.Loop → Bool) :
    ∑ y : O'.Loop → Bool, ∏ p ∈ C.pieces C', pieceColourValue C C' x y z p =
      ∏ K ∈ univ.image (C.glueCls C'),
        componentValue (portColour x z) (C.glueWeight C' K) (keptPorts O' K) := by
  classical
  have : Fintype (Quotient (C.glue C')) := Quotient.fintype _
  have hexp : ∏ K ∈ univ.image (C.glueCls C'),
      componentValue (portColour x z) (C.glueWeight C' K) (keptPorts O' K) =
      ∑ β ∈ univ.filter (fun β : Quotient (C.glue C') → Bool =>
          ∀ p, β (Quotient.mk _ (keepPort O' p)) = portColour x z p),
        ∏ q, colourPower (β q) (C.glueWeight C' (glueComponent C C' q)) := by
    rw [image_glueCls, prod_image fun q _ q' _ h => glueComponent_injective C C' h]
    simp only [componentValue]
    rw [Fintype.prod_sum, sum_filter]
    refine sum_congr rfl fun β _ => ?_
    split_ifs with h
    · refine prod_congr rfl fun q _ => if_pos fun p hp => ?_
      induction q using Quotient.inductionOn with | _ u =>
      rw [← h p]
      exact congrArg β (Quotient.sound
        ((C.glue C').symm ((C.mem_glueCls C').1 (mem_filter.1 hp).2)))
    · obtain ⟨p, hp⟩ := not_forall.1 h
      refine prod_eq_zero (mem_univ (Quotient.mk _ (keepPort O' p))) (if_neg fun h' => hp ?_)
      exact (h' p (mem_filter.2 ⟨mem_univ _,
        mem_filter.2 ⟨mem_univ _, (C.glue C').refl _⟩⟩)).symm
  rw [hexp, ← sum_filter_ne_zero]
  symm
  refine sum_bij_ne_zero (fun β _ _ l => β (Quotient.mk _ (Sum.inr (Sum.inr (Sum.inl l)))))
    ?_ ?_ ?_ ?_
  · intro β hβ hne
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [prod_pieceColourValue_eq C C' x _ z β ?_]
    · exact hne
    · rintro (i | l | l | l)
      exacts [i.elim0, (mem_filter.1 hβ).2 (Sum.inr (Sum.inl l)), rfl,
        (mem_filter.1 hβ).2 (Sum.inr (Sum.inr l))]
  · intro β₁ h₁ _ β₂ h₂ _ h
    funext q
    induction q using Quotient.inductionOn with | _ u =>
    rcases u with i | l | l | l
    exacts [i.elim0,
      ((mem_filter.1 h₁).2 (Sum.inr (Sum.inl l))).trans
        ((mem_filter.1 h₂).2 (Sum.inr (Sum.inl l))).symm,
      congrFun h l,
      ((mem_filter.1 h₁).2 (Sum.inr (Sum.inr l))).trans
        ((mem_filter.1 h₂).2 (Sum.inr (Sum.inr l))).symm]
  · intro y hy hne
    have hcompat : ∀ u v, (C.glue C').r u v → stackColour x y z u = stackColour x y z v :=
      fun u v huv => by
        by_contra h
        exact hne (prod_pieceColourValue_eq_zero C C' x y z huv h)
    refine ⟨Quotient.lift (stackColour x y z) hcompat,
      mem_filter.2 ⟨mem_univ _, fun p => stackColour_keepPort x y z p⟩, ?_, rfl⟩
    rw [← prod_pieceColourValue_eq C C' x y z _ fun _ => rfl]
    exact hne
  · intro β hβ _
    refine (prod_pieceColourValue_eq C C' x _ z β ?_).symm
    rintro (i | l | l | l)
    exacts [i.elim0, (mem_filter.1 hβ).2 (Sum.inr (Sum.inl l)), rfl,
      (mem_filter.1 hβ).2 (Sum.inr (Sum.inr l))]

/-- **The value of a composite** is the sum over the colours in the middle of the products. -/
theorem cobordismValue_comp (x : O.Loop → Bool) (z : O''.Loop → Bool) :
    cobordismValue x z (C.comp C') =
      ∑ y : O'.Loop → Bool, cobordismValue x y C * cobordismValue y z C' := by
  classical
  let clo : Multiset ℕ → GaussianInt :=
    fun s => (s.map fun g : ℕ => 1 + colourPower true (2 - 2 * (g : ℤ))).prod
  have hprod : ∀ y, cobordismValue x y C * cobordismValue y z C' =
      clo C.closed * clo C'.closed * ∏ p ∈ C.pieces C', pieceColourValue C C' x y z p := by
    intro y
    rw [cobordismValue_eq, cobordismValue_eq, pieces, prod_disjSum]
    simp only [clo, pieceColourValue]
    ring
  rw [sum_congr rfl fun y _ => hprod y, ← mul_sum, sum_prod_pieceColourValue, cobordismValue_eq]
  have hclosed : clo (C.comp C').closed = clo C.closed * clo C'.closed *
      ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ∀ p, keepPort O' p ∉ K,
        componentValue (portColour x z) (C.glueWeight C' K) (keptPorts O' K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.glueCls C')).filter fun K => ∀ p, keepPort O' p ∉ K).val.map
        (C.glueGenus C')).map fun g : ℕ => 1 + colourPower true (2 - 2 * (g : ℤ))).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    obtain ⟨hK, hno⟩ := mem_filter.1 hK
    obtain ⟨u, -, rfl⟩ := mem_image.1 hK
    have hempty : keptPorts O' (C.glueCls C' u) = ∅ :=
      filter_eq_empty_iff.2 fun p _ => hno p
    have h := C.two_mul_glueGenus C' u
    rw [show (univ.filter fun p => keepPort O' p ∈ C.glueCls C' u) = ∅ from hempty] at h
    have hw : C.glueWeight C' (C.glueCls C' u) = 2 - 2 * (C.glueGenus C' (C.glueCls C' u) : ℤ) := by
      simp [circleCount, pointCount] at h
      omega
    rw [Function.comp_apply, hempty, hw, componentValue]
    simp [colourPower, add_comm]
  have hopen : ∏ r ∈ univ.image (C.comp C').cls,
      componentValue (portColour x z) (partWeight O O'' (r.sup (C.comp C').genus) r) r =
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ p, keepPort O' p ∉ K,
          componentValue (portColour x z) (C.glueWeight C' K) (keptPorts O' K) := by
    rw [image_cls_comp, prod_image fun K₁ h₁ K₂ h₂ h => C.keptPorts_injOn C' h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨u, rfl⟩, p, hp⟩ := hK
    have hu : C.glueCls C' u = C.glueCls C' (keepPort O' p) :=
      (C.glueCls_eq_iff C').2 ((C.mem_glueCls C').1 hp)
    rw [hu]
    refine congrArg (componentValue _ · _) ?_
    have h := C.weight_comp C' p
    rw [Cobordism.weight, cls_comp] at h
    rw [← h, C.sup_genus_keptPorts C' (hu ▸ hp)]
    rfl
  change _ * clo (C.comp C').closed = _
  rw [hclosed, hopen, ← prod_filter_mul_prod_filter_not (univ.image (C.glueCls C'))
    (fun K => ∀ p, keepPort O' p ∉ K)]
  ring

end Glue

/-- The value of a cobordism whose components are the fibres of a labelling of its ports. -/
theorem cobordismValue_eq_prod_label {L : Type*} [DecidableEq L] (C : Cobordism O O')
    (f : Port O O' → L) (g : L → ℕ) (hf : ∀ p q, C.rel.r p q ↔ f p = f q)
    (hg : ∀ p, C.genus p = g (f p)) (x : O.Loop → Bool) (y : O'.Loop → Bool) :
    cobordismValue x y C =
      (∏ c ∈ univ.image f, componentValue (portColour x y)
        (partWeight O O' (g c) (univ.filter fun p => f p = c)) (univ.filter fun p => f p = c)) *
        (C.closed.map fun g : ℕ => 1 + colourPower true (2 - 2 * (g : ℤ))).prod := by
  have himg : univ.image C.cls = (univ.image f).image fun c => univ.filter fun p => f p = c := by
    rw [image_image]
    exact image_congr fun p _ => cls_eq_filter_of_label C f hf p
  rw [cobordismValue_eq, himg, prod_image]
  · congr 1
    refine prod_congr rfl fun c hc => ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 hc
    rw [← cls_eq_filter_of_label C f hf p, sup_genus_cls, hg]
  · intro c hc c' _ h
    obtain ⟨p, -, rfl⟩ := mem_image.1 hc
    have hp : p ∈ univ.filter fun q => f q = c' := by
      rw [← show (univ.filter fun q => f q = f p) = univ.filter fun q => f q = c' from h]
      exact mem_filter.2 ⟨mem_univ _, rfl⟩
    exact (mem_filter.1 hp).2

/-- A product cobordism between equal colours has the value one. -/
theorem cobordismValue_id (O : Smoothing 0) (x : O.Loop → Bool) :
    cobordismValue x x (Cobordism.id O) = 1 := by
  rw [cobordismValue_eq, image_cls_id, show (Cobordism.id O).closed = 0 from rfl,
    Multiset.map_zero, Multiset.prod_zero, mul_one]
  refine prod_eq_one fun r hr => ?_
  obtain ⟨l, -, rfl⟩ := mem_image.1 hr
  have hg : ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)).sup
      (Cobordism.id O).genus = 0 :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
  have hc : circleCount O O ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr l)} : Finset (Port O O)) =
      2 := by
    simp [circleCount, filter_or, filter_eq']
  rw [componentValue_eq (p := Sum.inr (Sum.inl l)) (b := x l) (mem_insert_self _ _) (fun q hq => ?_),
    hg, partWeight, hc]
  · cases x l <;> simp [colourPower, pointCount]
  · rcases mem_insert.1 hq with rfl | hq
    · rfl
    · rw [mem_singleton.1 hq]
      rfl

/-- The colours and weights of a tube between two of four further loops and two discs. -/
def tubeColourFactor (a b : Fin 4) (u : Fin 4 → Bool) : GaussianInt :=
  ∏ j ∈ univ.image fun j => if j = b then a else j,
    componentValue u (2 - #{j' | (if j' = b then a else j') = j})
      (univ.filter fun j' => (if j' = b then a else j') = j)

/-- The relation `4Tu` for the tubes and discs. -/
theorem tubeColourFactor_fourTu (u : Fin 4 → Bool) :
    tubeColourFactor 0 1 u + tubeColourFactor 2 3 u =
      tubeColourFactor 0 2 u + tubeColourFactor 1 3 u := by
  revert u
  decide +kernel

/-- The value of a cobordism made of a product, a tube between two of four further loops and two
discs. -/
theorem cobordismValue_tube (e : O'.Loop ≃ O.Loop ⊕ Fin 4) (a b : Fin 4) (C : Cobordism O O')
    (hrel : ∀ p q, C.rel.r p q ↔ tubeLab e a b p = tubeLab e a b q) (hgenus : ∀ p, C.genus p = 0)
    (hclosed : C.closed = 0) (x : O.Loop → Bool) (y : O'.Loop → Bool) :
    cobordismValue x y C =
      (∏ l : O.Loop, componentValue (fun s => cond s (x l) (y (e.symm (Sum.inl l)))) 0 univ) *
        tubeColourFactor a b fun j => y (e.symm (Sum.inr j)) := by
  rw [cobordismValue_eq_prod_label C (tubeLab e a b) (fun _ => 0) hrel hgenus x y, hclosed,
    Multiset.map_zero, Multiset.prod_zero, mul_one, image_tubeLab, prod_disjSum, tubeColourFactor]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    have hfib : (univ.filter fun p : Port O O' => tubeLab e a b p = Sum.inl l) =
        {Sum.inr (Sum.inl l), Sum.inr (Sum.inr (e.symm (Sum.inl l)))} := by
      ext p
      rw [mem_filter, and_iff_right (mem_univ p)]
      rcases p with i | m | m
      · exact i.elim0
      · simp [tubeLab]
      · rcases h : e m with l' | j' <;> simp [tubeLab, h, Equiv.eq_symm_apply]
    have hc : circleCount O O'
        ({Sum.inr (Sum.inl l), Sum.inr (Sum.inr (e.symm (Sum.inl l)))} : Finset (Port O O')) =
          2 := by
      simp [circleCount, filter_or, filter_eq']
    have hu : (univ : Finset Bool) = {true, false} := rfl
    rw [hfib, partWeight, hc, componentValue, componentValue, hu]
    simp [portColour, pointCount, and_comm]
  · refine prod_congr rfl fun j _ => ?_
    have hinj : Function.Injective fun j' : Fin 4 =>
        (Sum.inr (Sum.inr (e.symm (Sum.inr j'))) : Port O O') := fun _ _ h => by simpa using h
    have hfib : (univ.filter fun p : Port O O' => tubeLab e a b p = Sum.inr j) =
        (univ.filter fun j' => (if j' = b then a else j') = j).image
          fun j' => (Sum.inr (Sum.inr (e.symm (Sum.inr j'))) : Port O O') := by
      ext p
      rw [mem_filter, and_iff_right (mem_univ p)]
      rcases p with i | m | m
      · exact i.elim0
      · simp [tubeLab]
      · rcases h : e m with l' | j' <;> simp [tubeLab, h, Equiv.symm_apply_eq]
    have hc : circleCount O O' ((univ.filter fun j' => (if j' = b then a else j') = j).image
        fun j' => (Sum.inr (Sum.inr (e.symm (Sum.inr j'))) : Port O O')) =
        #{j' | (if j' = b then a else j') = j} := by
      unfold circleCount
      simp only [univ_eq_empty, filter_empty, image_empty, card_empty, zero_add]
      refine (congrArg Finset.card ?_).trans
        (card_image_of_injective _ (f := fun j' => (Sum.inr (e.symm (Sum.inr j')) :
          O.Loop ⊕ O'.Loop)) fun _ _ h => hinj (congrArg Sum.inr h))
      ext p
      rcases p with m | m <;> simp
    rw [hfib, partWeight, hc, componentValue, componentValue]
    refine sum_congr rfl fun bb _ => ?_
    by_cases h : ∀ p ∈ univ.filter (fun j' => (if j' = b then a else j') = j),
        y (e.symm (Sum.inr p)) = bb
    · rw [if_pos h, if_pos (fun p hp => ?_)]
      · simp [pointCount]
      · obtain ⟨j', hj', rfl⟩ := mem_image.1 hp
        exact h j' hj'
    · rw [if_neg h, if_neg fun h' => h fun j' hj' => h' _ (mem_image_of_mem _ hj')]

/-- The values of a formal sum add. -/
theorem sum_cobordismValue_add (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (f g : Cobordism O O' →₀ ℤ) :
    ((f + g).sum fun C r => r • cobordismValue x y C) =
      (f.sum fun C r => r • cobordismValue x y C) + g.sum fun C r => r • cobordismValue x y C :=
  Finsupp.sum_add_index' (h := fun C r => r • cobordismValue x y C) (fun _ => zero_smul ℤ _)
    fun _ _ _ => add_smul _ _ _

/-- The value of a multiple of a cobordism. -/
theorem sum_cobordismValue_single (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (C : Cobordism O O') (r : ℤ) :
    ((Finsupp.single C r).sum fun C r => r • cobordismValue x y C) = r • cobordismValue x y C :=
  Finsupp.sum_single_index (h := fun C r => r • cobordismValue x y C) (zero_smul ℤ _)

/-- The value as an additive map. -/
noncomputable def colourValueHom (x : O.Loop → Bool) (y : O'.Loop → Bool) :
    (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ GaussianInt :=
  AddMonoidHom.mk' (colourValue x y) (sum_cobordismValue_add x y)

/-- The value of one cobordism. -/
theorem colourValueHom_freeMk (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') :
    colourValueHom x y (Cob3.freeMk C) = cobordismValue x y C :=
  (sum_cobordismValue_single x y C 1).trans (one_smul _ _)

/-- The value of the identity is one. -/
theorem colourValue_id (O : Smoothing 0) (x : O.Loop → Bool) :
    colourValue x x (𝟙 (Cob3.freeOf O)) = 1 :=
  ((sum_cobordismValue_single x x _ 1).trans (one_smul _ _)).trans (cobordismValue_id O x)

/-- The values of formal combinations compose like matrices. -/
theorem colourValue_comp (x : O.Loop → Bool) (z : O''.Loop → Bool)
    (f : Cobordism O O' →₀ ℤ) (g : Cobordism O' O'' →₀ ℤ) :
    ((f.sum fun C r => g.sum fun C' s => Finsupp.single (C.comp C') (r * s)).sum fun D r =>
        r • cobordismValue x z D) =
      ∑ y : O'.Loop → Bool, (f.sum fun C r => r • cobordismValue x y C) *
        (g.sum fun C' s => s • cobordismValue y z C') := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun C => by simp) (fun C r₁ r₂ => by
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add), sum_cobordismValue_add, h₁, h₂, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [sum_cobordismValue_add, add_mul]
  | single C r =>
    rw [Finsupp.sum_single_index (by simp)]
    simp only [sum_cobordismValue_single]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun C' => by simp) (fun C' s₁ s₂ => by
        rw [mul_add, Finsupp.single_add]), sum_cobordismValue_add, h₁, h₂, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [sum_cobordismValue_add, mul_add]
    | single C' s =>
      rw [Finsupp.sum_single_index (by simp), sum_cobordismValue_single, cobordismValue_comp,
        smul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_cobordismValue_single]
      simp only [zsmul_eq_mul, Int.cast_mul]
      ring

/-- The value of a composite of formal combinations. -/
theorem colourValueHom_comp (x : O.Loop → Bool) (z : O''.Loop → Bool)
    (f : Cob3.freeOf O ⟶ Cob3.freeOf O') (g : Cob3.freeOf O' ⟶ Cob3.freeOf O'') :
    colourValueHom x z (f ≫ g) = ∑ y, colourValueHom x y f * colourValueHom y z g :=
  colourValue_comp x z f g

/-- The values vanish on the combinations that the relations `S`, `T` and `4Tu` set to zero. -/
theorem colourValueHom_eq_zero_of_mem_localGen (x : O.Loop → Bool) (y : O'.Loop → Bool)
    {w : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hw : w ∈ localGen O O') :
    colourValueHom x y w = 0 := by
  rcases hw with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [colourValueHom_freeMk, cobordismValue_eq]
    exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero
      (Multiset.mem_map.2 ⟨0, hC, by decide +kernel⟩))
  · rw [map_sub, map_add, colourValueHom_freeMk, colourValueHom_freeMk, cobordismValue_eq,
      cobordismValue_eq]
    have h : 1 + colourPower true (2 - 2 * ((1 : ℕ) : ℤ)) = 2 := by decide +kernel
    change _ * ((1 ::ₘ C.closed).map _).prod - _ = 0
    rw [Multiset.map_cons, Multiset.prod_cons, h]
    change (∏ K ∈ univ.image C.cls,
      componentValue (portColour x y) (partWeight O O' (K.sup C.genus) K) K) * _ - _ = 0
    ring
  · simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, map_add, map_neg, colourValueHom_freeMk, cobordismValue_comp]
    rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_eq_zero fun u _ => ?_
    have htube : ∀ a b : Fin 4, cobordismValue x u (Cobordism.tube O a b) =
        (∏ l : O.Loop, componentValue (fun s => cond s (x l) (u (Sum.inl l))) 0 univ) *
          tubeColourFactor a b fun j => u (Sum.inr j) := fun a b =>
      cobordismValue_tube (Equiv.refl _ : (O.addLoops 4).Loop ≃ O.Loop ⊕ Fin 4) a b _
        (fun p q => by
          have hlab : ∀ p : Port O (O.addLoops 4), tubeLabel O a b p =
              Sum.inr (tubeLab (Equiv.refl _ : (O.addLoops 4).Loop ≃ O.Loop ⊕ Fin 4) a b p) := by
            rintro (i | l | l | j)
            exacts [i.elim0, rfl, rfl, rfl]
          change tubeLabel O a b p = tubeLabel O a b q ↔ _
          rw [hlab, hlab]
          exact Sum.inr_injective.eq_iff) (fun _ => rfl) rfl x u
    simp only [htube]
    linear_combination
      ((∏ l : O.Loop, componentValue (fun s => cond s (x l) (u (Sum.inl l))) 0 univ) *
        cobordismValue u y D) * tubeColourFactor_fourTu fun j => u (Sum.inr j)

/-- **The value between two colourings depends only on the class modulo the local relations.** -/
theorem colourValue_congr (x : O.Loop → Bool) (y : O'.Loop → Bool)
    {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : (Cob3l.quotient 0).map f = (Cob3l.quotient 0).map g) :
    colourValue x y f = colourValue x y g := by
  have h' : localRel 0 f g := (CategoryTheory.Quotient.functor_map_eq_iff (localRel 0) f g).1 h
  rw [← sub_eq_zero]
  refine ((colourValueHom x y).map_sub f g).symm.trans ?_
  refine AddSubgroup.closure_induction (p := fun w _ => colourValueHom x y w = 0) ?_ ?_ ?_ ?_ h'
  · rintro w ⟨P, P', a, t, b, ht, rfl⟩
    rw [colourValueHom_comp]
    refine sum_eq_zero fun u _ => ?_
    rw [colourValueHom_comp]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun v _ => ?_)
    rw [colourValueHom_eq_zero_of_mem_localGen u v ht, zero_mul]
  · exact map_zero _
  · intro v w _ _ hv hw
    rw [map_add, hv, hw, add_zero]
  · intro w _ hw
    rw [map_neg, hw, neg_zero]

end Export
