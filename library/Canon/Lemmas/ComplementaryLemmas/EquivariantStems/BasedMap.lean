import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Based maps between one-point compactifications

A based map `A ∪ ∞ → B ∪ ∞` is given by its values at the points of `A`. Families of based maps
are continuous when they are continuous on `T × (A ∪ ∞)`; for Hausdorff spaces and a compact
parameter space this says that preimages of open sets are open and preimages of compact sets are
compact. With this description, disjoint unions and smash products of families are continuous.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

variable {A B C D A' B' C' : Type*}

/-- A based map `A ∪ ∞ → B ∪ ∞`, given by its values at the points of `A`. -/
structure BasedMap (A B : Type*) where
  /-- The values at the finite points. -/
  toFun : A → OnePoint B

namespace BasedMap

instance : CoeFun (BasedMap A B) fun _ => A → OnePoint B := ⟨toFun⟩

@[ext] lemma ext {F G : BasedMap A B} (h : ∀ a, F a = G a) : F = G :=
  congrArg mk (funext h)

/-- The based map as a map `A ∪ ∞ → B ∪ ∞`. -/
def extend (F : BasedMap A B) : OnePoint A → OnePoint B := fun z => z.elim ∞ F

@[simp] lemma extend_infty (F : BasedMap A B) : F.extend ∞ = ∞ := rfl

@[simp] lemma extend_coe (F : BasedMap A B) (a : A) : F.extend a = F a := rfl

/-- The based map of a map `A → B`. -/
def ofFun (f : A → B) : BasedMap A B := ⟨fun a => f a⟩

@[simp] lemma ofFun_apply (f : A → B) (a : A) : ofFun f a = f a := rfl

/-- The composite `F ∘ G` of based maps. -/
def comp (F : BasedMap B C) (G : BasedMap A B) : BasedMap A C :=
  ⟨fun a => F.extend (G a)⟩

lemma comp_apply (F : BasedMap B C) (G : BasedMap A B) (a : A) : F.comp G a = F.extend (G a) := rfl

lemma extend_comp (F : BasedMap B C) (G : BasedMap A B) (z : OnePoint A) :
    (F.comp G).extend z = F.extend (G.extend z) := by
  induction z using OnePoint.rec <;> rfl

lemma comp_assoc (F : BasedMap C D) (G : BasedMap B C) (H : BasedMap A B) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext fun a => extend_comp F G (H a)

@[simp] lemma extend_ofFun_id (z : OnePoint A) : (ofFun (id : A → A)).extend z = z := by
  induction z using OnePoint.rec <;> rfl

lemma ofFun_id_comp (F : BasedMap A B) : (ofFun id).comp F = F :=
  ext fun a => extend_ofFun_id (F a)

lemma comp_ofFun_id (F : BasedMap A B) : F.comp (ofFun id) = F := rfl

lemma ofFun_comp (f : B → C) (g : A → B) : (ofFun f).comp (ofFun g) = ofFun (f ∘ g) := rfl

/-- Based maps of `A ∪ ∞` to itself form a monoid. -/
instance : Monoid (BasedMap A A) where
  mul := comp
  one := ofFun id
  mul_assoc := comp_assoc
  one_mul := ofFun_id_comp
  mul_one := comp_ofFun_id

lemma mul_def (F G : BasedMap A A) : F * G = F.comp G := rfl

lemma mul_apply (F G : BasedMap A A) (a : A) : (F * G) a = F.extend (G a) := rfl

lemma one_apply (a : A) : (1 : BasedMap A A) a = a := rfl

/-- The constant map to the base point. -/
instance : Zero (BasedMap A B) := ⟨⟨fun _ => ∞⟩⟩

lemma zero_apply (a : A) : (0 : BasedMap A B) a = ∞ := rfl

@[simp] lemma extend_zero (z : OnePoint A) : (0 : BasedMap A B).extend z = ∞ := by
  induction z using OnePoint.rec <;> rfl

@[simp] lemma comp_zero (F : BasedMap B C) : F.comp (0 : BasedMap A B) = 0 := rfl

@[simp] lemma zero_comp (F : BasedMap A B) : (0 : BasedMap B C).comp F = 0 :=
  ext fun a => extend_zero (F a)

/-! ### Disjoint unions -/

/-- The map that is `F` where `F` is finite, and `G` elsewhere. -/
def union (F G : BasedMap A B) : BasedMap A B :=
  ⟨fun a => (F a).elim (G a) (↑)⟩

/-- At every point one of the two maps takes the value `∞`. -/
def Disj (F G : BasedMap A B) : Prop := ∀ a, F a = ∞ ∨ G a = ∞

lemma union_of_left {F G : BasedMap A B} {a : A} (h : F a = ∞) : F.union G a = G a := by
  simp [union, h]

lemma union_of_right {F G : BasedMap A B} {a : A} (h : G a = ∞) : F.union G a = F a := by
  change (F a).elim (G a) (↑) = F a
  generalize F a = z
  induction z using OnePoint.rec <;> simp [h]

lemma Disj.symm {F G : BasedMap A B} (h : Disj F G) : Disj G F := fun a => (h a).symm

lemma Disj.comp_left {F G : BasedMap A B} (h : Disj F G) (K L : BasedMap B C) :
    Disj (K.comp F) (L.comp G) := fun a => (h a).imp (fun h => by simp [comp_apply, h])
      fun h => by simp [comp_apply, h]

lemma Disj.comp_right {F G : BasedMap B C} (h : Disj F G) (K : BasedMap A B) :
    Disj (F.comp K) (G.comp K) := fun a => by
  simp only [comp_apply]
  generalize K a = z
  induction z using OnePoint.rec with
  | infty => simp
  | coe b => exact h b

lemma union_comm {F G : BasedMap A B} (h : Disj F G) : F.union G = G.union F := ext fun a => by
  rcases h a with h | h
  · rw [union_of_left h, union_of_right h]
  · rw [union_of_left h, union_of_right h]

lemma comp_union {F G : BasedMap A B} (h : Disj F G) (K : BasedMap B C) :
    K.comp (F.union G) = (K.comp F).union (K.comp G) := ext fun a => by
  rcases h a with h | h
  · rw [comp_apply, union_of_left h, union_of_left (by simp [comp_apply, h]), comp_apply]
  · rw [comp_apply, union_of_right h, union_of_right (by simp [comp_apply, h]), comp_apply]

lemma union_comp (F G : BasedMap B C) (K : BasedMap A B) :
    (F.union G).comp K = (F.comp K).union (G.comp K) := ext fun a => by
  simp only [comp_apply, union]
  generalize K a = z
  induction z using OnePoint.rec <;> simp

/-! ### Smash products -/

/-- The smash product `F ∧ G` of two based maps. -/
def smash (F : BasedMap A B) (G : BasedMap A' B') : BasedMap (A × A') (B × B') :=
  ⟨fun p => (F p.1).elim ∞ fun b => (G p.2).elim ∞ fun b' => ((b, b') : B × B')⟩

lemma smash_apply_coe {F : BasedMap A B} {G : BasedMap A' B'} {a : A} {a' : A'} {b : B} {b' : B'}
    (h : F a = b) (h' : G a' = b') : F.smash G (a, a') = ((b, b') : B × B') := by
  simp [smash, h, h']

lemma smash_apply_left {F : BasedMap A B} (G : BasedMap A' B') {a : A} (a' : A')
    (h : F a = ∞) : F.smash G (a, a') = ∞ := by
  simp [smash, h]

lemma smash_apply_right (F : BasedMap A B) {G : BasedMap A' B'} (a : A) {a' : A'}
    (h : G a' = ∞) : F.smash G (a, a') = ∞ := by
  change ((F a).elim ∞ fun b => (G a').elim ∞ fun b' =>
    (((b, b') : B × B') : OnePoint (B × B'))) = ∞
  generalize F a = z
  induction z using OnePoint.rec <;> simp [h]

lemma eq_infty_or (F : BasedMap A B) (a : A) : F a = ∞ ∨ ∃ b : B, F a = b := by
  generalize F a = z
  induction z using OnePoint.rec <;> simp

lemma smash_comp (F : BasedMap B C) (F' : BasedMap B' C') (G : BasedMap A B)
    (G' : BasedMap A' B') :
    (F.comp G).smash (F'.comp G') = (F.smash F').comp (G.smash G') := ext fun ⟨a, a'⟩ => by
  obtain h | ⟨b, h⟩ := G.eq_infty_or a
  · rw [smash_apply_left _ _ (by simp [comp_apply, h]), comp_apply, smash_apply_left _ _ h,
      extend_infty]
  obtain h' | ⟨b', h'⟩ := G'.eq_infty_or a'
  · rw [smash_apply_right _ _ (by simp [comp_apply, h']), comp_apply, smash_apply_right _ _ h',
      extend_infty]
  rw [comp_apply, smash_apply_coe h h', extend_coe]
  simp [smash, comp_apply, h, h']

lemma smash_one : (1 : BasedMap A A).smash (1 : BasedMap A' A') = 1 := rfl

/-! ### Continuous families -/

section Topology

variable {T : Type*} [TopologicalSpace T] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace A'] [TopologicalSpace B']

/-- A family of based maps is continuous if it is continuous as a map `T × (A ∪ ∞) → B ∪ ∞`. -/
def IsFamily (F : T → BasedMap A B) : Prop :=
  Continuous fun p : T × OnePoint A => (F p.1).extend p.2

lemma IsFamily.comp {F : T → BasedMap B C} {G : T → BasedMap A B} (hF : IsFamily F)
    (hG : IsFamily G) : IsFamily fun t => (F t).comp (G t) := by
  have h : Continuous fun p : T × OnePoint A => (F p.1).extend ((G p.1).extend p.2) :=
    Continuous.comp (g := fun q : T × OnePoint B => (F q.1).extend q.2) hF
      (continuous_fst.prodMk hG)
  exact h.congr fun p => (extend_comp _ _ _).symm

/-- Families of based maps of Hausdorff spaces with compact parameter space: a family is
continuous if and only if preimages of open sets are open and preimages of compact sets are
compact. -/
theorem isFamily_iff [T2Space T] [CompactSpace T] [T2Space A] [T2Space B]
    (F : T → BasedMap A B) :
    IsFamily F ↔ (∀ U : Set B, IsOpen U →
        IsOpen {p : T × A | F p.1 p.2 ∈ ((↑) '' U : Set (OnePoint B))}) ∧
      ∀ K : Set B, IsCompact K →
        IsCompact {p : T × A | F p.1 p.2 ∈ ((↑) '' K : Set (OnePoint B))} := by
  have hi : IsOpenEmbedding (Prod.map id (↑) : T × A → T × OnePoint A) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
  constructor
  · intro h
    refine ⟨fun U hU => ?_, fun K hK => ?_⟩
    · exact ((isOpen_image_coe.2 hU).preimage h).preimage hi.continuous
    · have h1 : IsCompact ((fun p : T × OnePoint A => (F p.1).extend p.2) ⁻¹' ((↑) '' K)) :=
        ((isClosed_image_coe.2 ⟨hK.isClosed, hK⟩).preimage h).isCompact
      refine (hi.isInducing.isCompact_preimage_iff ?_).2 h1
      rintro ⟨t, z⟩ hz
      induction z using OnePoint.rec with
      | infty => exact absurd hz (by simp)
      | coe a => exact ⟨(t, a), rfl⟩
  · rintro ⟨h1, h2⟩
    refine continuous_def.2 fun V hV => ?_
    by_cases hV' : ∞ ∈ V
    · set K : Set B := ((↑) ⁻¹' V)ᶜ
      have hK : IsCompact K := ((isOpen_iff_of_mem hV').1 hV).2
      have hKV : Vᶜ = ((↑) '' K : Set (OnePoint B)) := by
        ext z
        induction z using OnePoint.rec <;> simp [K, hV']
      set Z : Set (T × A) := {p : T × A | F p.1 p.2 ∈ ((↑) '' K : Set (OnePoint B))}
      have hZ : IsCompact Z := h2 K hK
      have hZ' : IsClosed (Prod.snd '' Z) := (hZ.image continuous_snd).isClosed
      have e : ((fun p : T × OnePoint A => (F p.1).extend p.2) ⁻¹' V) =
          (univ ×ˢ ((↑) '' (Prod.snd '' Z))ᶜ) ∪ (Prod.map id (↑)) '' Zᶜ := by
        ext ⟨t, z⟩
        induction z using OnePoint.rec with
        | infty => simp [hV']
        | coe a =>
          have : F t a ∈ V ↔ (t, a) ∉ Z := by
            rw [← notMem_compl_iff, hKV]; rfl
          simp only [mem_preimage, extend_coe, this]
          constructor
          · exact fun h => Or.inr ⟨(t, a), h, rfl⟩
          · rintro (⟨-, h⟩ | ⟨⟨t', a'⟩, h, h'⟩)
            · exact fun hz => h ⟨a, ⟨(t, a), hz, rfl⟩, rfl⟩
            · obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h'
              obtain rfl := coe_injective h'
              exact h
      rw [e]
      exact (isOpen_univ.prod (isOpen_compl_image_coe.2 ⟨hZ', hZ.image continuous_snd⟩)).union
        (hi.isOpenMap _ hZ.isClosed.isOpen_compl)
    · have hV2 : V = ((↑) '' ((↑) ⁻¹' V : Set B) : Set (OnePoint B)) := by
        ext z
        induction z using OnePoint.rec <;> simp [hV']
      have e : ((fun p : T × OnePoint A => (F p.1).extend p.2) ⁻¹' V) = (Prod.map id (↑)) ''
          {p : T × A | F p.1 p.2 ∈ ((↑) '' ((↑) ⁻¹' V : Set B) : Set (OnePoint B))} := by
        rw [← hV2]
        ext ⟨t, z⟩
        induction z using OnePoint.rec with
        | infty => simp [hV']
        | coe a => simp
      rw [e]
      exact hi.isOpenMap _ (h1 _ ((isOpen_iff_of_notMem hV').1 hV))

lemma IsFamily.continuous {F : T → BasedMap A B} (h : IsFamily F) (t : T) :
    Continuous (F t).extend :=
  Continuous.comp (g := fun q : T × OnePoint A => (F q.1).extend q.2) h
    (continuous_const.prodMk continuous_id)

lemma isFamily_const {F : BasedMap A B} (h : Continuous F.extend) : IsFamily fun _ : T => F :=
  h.comp continuous_snd

lemma IsFamily.reparam {T' : Type*} [TopologicalSpace T'] {F : T → BasedMap A B} (h : IsFamily F)
    {f : T' → T} (hf : Continuous f) : IsFamily fun t => F (f t) :=
  Continuous.comp (g := fun q : T × OnePoint A => (F q.1).extend q.2) h
    ((hf.comp continuous_fst).prodMk continuous_snd)

variable [T2Space T] [CompactSpace T] [T2Space A] [T2Space B] [T2Space A'] [T2Space B']

/-- The union of two disjoint continuous families is continuous. -/
lemma IsFamily.union {F G : T → BasedMap A B} (hF : IsFamily F) (hG : IsFamily G)
    (h : ∀ t, Disj (F t) (G t)) : IsFamily fun t => (F t).union (G t) := by
  have e (S : Set B) : {p : T × A | (F p.1).union (G p.1) p.2 ∈ ((↑) '' S : Set (OnePoint B))} =
      {p : T × A | F p.1 p.2 ∈ ((↑) '' S : Set (OnePoint B))} ∪
        {p : T × A | G p.1 p.2 ∈ ((↑) '' S : Set (OnePoint B))} := by
    ext ⟨t, a⟩
    rcases h t a with h | h
    · simp [union_of_left h, h]
    · simp [union_of_right h, h]
  rw [isFamily_iff] at hF hG ⊢
  refine ⟨fun U hU => ?_, fun K hK => ?_⟩
  · rw [e]; exact (hF.1 U hU).union (hG.1 U hU)
  · rw [e]; exact (hF.2 K hK).union (hG.2 K hK)

/-- The smash product of two continuous families is continuous. -/
lemma IsFamily.smash {F : T → BasedMap A B} {G : T → BasedMap A' B'} (hF : IsFamily F)
    (hG : IsFamily G) : IsFamily fun t => (F t).smash (G t) := by
  have e (S : Set (B × B')) (t : T) (a : A) (a' : A') :
      (F t).smash (G t) (a, a') ∈ ((↑) '' S : Set (OnePoint (B × B'))) ↔
        ∃ b b', (b, b') ∈ S ∧ F t a = b ∧ G t a' = b' := by
    obtain h | ⟨b, h⟩ := (F t).eq_infty_or a
    · simp [smash_apply_left _ _ h, h]
    obtain h' | ⟨b', h'⟩ := (G t).eq_infty_or a'
    · simp [smash_apply_right _ _ h', h']
    · simp [smash_apply_coe h h', h, h']
  rw [isFamily_iff] at hF hG ⊢
  refine ⟨fun U hU => ?_, fun K hK => ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro ⟨t, a, a'⟩ h
    obtain ⟨b, b', hb, h1, h2⟩ := (e U t a a').1 h
    obtain ⟨V, V', hV, hV', h3, h4, h5⟩ := isOpen_prod_iff.1 hU b b' hb
    have o1 := ((hF.1 V hV).preimage (f := fun p : T × A × A' => (p.1, p.2.1)) (by fun_prop))
    have o2 := ((hG.1 V' hV').preimage (f := fun p : T × A × A' => (p.1, p.2.2)) (by fun_prop))
    refine Filter.mem_of_superset ((o1.inter o2).mem_nhds ⟨⟨b, h3, h1.symm⟩, ⟨b', h4, h2.symm⟩⟩) ?_
    rintro ⟨s, c, c'⟩ ⟨⟨d, h6, h7⟩, ⟨d', h8, h9⟩⟩
    exact (e U s c c').2 ⟨d, d', h5 ⟨h6, h8⟩, h7.symm, h9.symm⟩
  · have k1 := hF.2 _ (hK.image continuous_fst)
    have k2 := hG.2 _ (hK.image continuous_snd)
    have k3 : IsCompact ((univ : Set T) ×ˢ ((Prod.snd '' {p : T × A | F p.1 p.2 ∈
        ((↑) '' (Prod.fst '' K) : Set (OnePoint B))}) ×ˢ (Prod.snd '' {p : T × A' | G p.1 p.2 ∈
        ((↑) '' (Prod.snd '' K) : Set (OnePoint B'))}))) :=
      isCompact_univ.prod ((k1.image continuous_snd).prod (k2.image continuous_snd))
    refine k3.of_isClosed_subset (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 ?_)) ?_
    · rintro ⟨t, a, a'⟩ h
      have o1 := (k1.isClosed.isOpen_compl.preimage (f := fun p : T × A × A' => (p.1, p.2.1))
        (by fun_prop))
      have o2 := (k2.isClosed.isOpen_compl.preimage (f := fun p : T × A × A' => (p.1, p.2.2))
        (by fun_prop))
      by_cases h1 : (t, a, a') ∈ (fun p : T × A × A' => (p.1, p.2.1)) ⁻¹' {p : T × A | F p.1 p.2 ∈
        ((↑) '' (Prod.fst '' K) : Set (OnePoint B))}ᶜ
      · refine Filter.mem_of_superset (o1.mem_nhds h1) ?_
        rintro ⟨s, c, c'⟩ h2 h3
        obtain ⟨b, b', hb, h4, h5⟩ := (e K s c c').1 h3
        exact h2 ⟨b, ⟨(b, b'), hb, rfl⟩, h4.symm⟩
      by_cases h2 : (t, a, a') ∈ (fun p : T × A × A' => (p.1, p.2.2)) ⁻¹' {p : T × A' | G p.1 p.2 ∈
        ((↑) '' (Prod.snd '' K) : Set (OnePoint B'))}ᶜ
      · refine Filter.mem_of_superset (o2.mem_nhds h2) ?_
        rintro ⟨s, c, c'⟩ h2 h3
        obtain ⟨b, b', hb, h4, h5⟩ := (e K s c c').1 h3
        exact h2 ⟨b', ⟨(b, b'), hb, rfl⟩, h5.symm⟩
      obtain ⟨b, -, hb⟩ := not_not.1 h1
      obtain ⟨b', -, hb'⟩ := not_not.1 h2
      have hbK : (b, b') ∈ Kᶜ := fun hbK => h ((e K t a a').2 ⟨b, b', hbK, hb.symm, hb'.symm⟩)
      obtain ⟨V, V', hV, hV', h3, h4, h5⟩ := isOpen_prod_iff.1 hK.isClosed.isOpen_compl b b' hbK
      have o1 := ((hF.1 V hV).preimage (f := fun p : T × A × A' => (p.1, p.2.1)) (by fun_prop))
      have o2 := ((hG.1 V' hV').preimage (f := fun p : T × A × A' => (p.1, p.2.2)) (by fun_prop))
      refine Filter.mem_of_superset ((o1.inter o2).mem_nhds ⟨⟨b, h3, hb⟩, ⟨b', h4, hb'⟩⟩) ?_
      rintro ⟨s, c, c'⟩ ⟨⟨d, h6, h7⟩, ⟨d', h8, h9⟩⟩ h10
      obtain ⟨x, x', hx, h11, h12⟩ := (e K s c c').1 h10
      obtain rfl := coe_injective (h7.trans h11)
      obtain rfl := coe_injective (h9.trans h12)
      exact h5 ⟨h6, h8⟩ hx
    · rintro ⟨t, a, a'⟩ h
      obtain ⟨b, b', hb, h1, h2⟩ := (e K t a a').1 h
      exact ⟨trivial, ⟨(t, a), ⟨b, ⟨(b, b'), hb, rfl⟩, h1.symm⟩, rfl⟩,
        ⟨(t, a'), ⟨b', ⟨(b, b'), hb, rfl⟩, h2.symm⟩, rfl⟩⟩

/-- A family of maps `A → B` for which preimages of compact sets are compact is a continuous
family of based maps. -/
lemma isFamily_ofFun {f : T → A → B} (hf : Continuous fun p : T × A => f p.1 p.2)
    (h : ∀ K : Set B, IsCompact K → IsCompact {p : T × A | f p.1 p.2 ∈ K}) :
    IsFamily fun t => ofFun (f t) := by
  rw [isFamily_iff]
  have e (S : Set B) : {p : T × A | ofFun (f p.1) p.2 ∈ ((↑) '' S : Set (OnePoint B))} =
      {p : T × A | f p.1 p.2 ∈ S} := by
    ext; simp
  exact ⟨fun U hU => by rw [e]; exact hU.preimage hf, fun K hK => by rw [e]; exact h K hK⟩

/-- A continuous family of maps `A → B` with a continuous left inverse is a continuous family of
based maps. -/
lemma isFamily_ofFun_of_leftInverse {f : T → A → B} {g : T → B → A}
    (hf : Continuous fun p : T × A => f p.1 p.2) (hg : Continuous fun p : T × B => g p.1 p.2)
    (h : ∀ t a, g t (f t a) = a) : IsFamily fun t => ofFun (f t) := by
  refine isFamily_ofFun hf fun K hK => ?_
  refine ((isCompact_univ.prod hK).image (continuous_fst.prodMk hg)).of_isClosed_subset
    (hK.isClosed.preimage hf) ?_
  rintro ⟨t, a⟩ ha
  exact ⟨(t, f t a), ⟨trivial, ha⟩, by simp [h]⟩

omit [T2Space T] [CompactSpace T] in
lemma continuous_extend_ofFun {f : A → B} {g : B → A} (hf : Continuous f) (hg : Continuous g)
    (h : Function.LeftInverse g f) : Continuous (ofFun f).extend :=
  (isFamily_ofFun_of_leftInverse (T := Unit) (f := fun _ => f) (g := fun _ => g)
    (hf.comp continuous_snd) (hg.comp continuous_snd) fun _ => h).continuous ()

end Topology

end BasedMap

end ComplementaryLemmas.EquivariantStems
