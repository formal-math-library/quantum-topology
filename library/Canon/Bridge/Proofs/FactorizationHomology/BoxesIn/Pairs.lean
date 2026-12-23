import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.CubeFamilies
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Extended
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Levels
import Canon.Bridge.Proofs.InfinityCat.ChainColimit.LevelEquivalences
import Canon.Bridge.Proofs.InfinityCat.SiftedLocalization

/-!
# Pairs of families of disjoint boxes that refine one family

Not all pairs of families of disjoint boxes in an open set refine one family, but those that do have
the same levels of chains as all pairs. Indeed pairs are the families in two disjoint cubes, and
finitely many points of two copies of the open set lie in the two copies of one family.

## Main definitions

* `FactorizationHomology.BoxesInOne.toCubes`: pairs of families as families in two cubes.
* `FactorizationHomology.BoxesInOne.haveBound`: the pairs that refine one family.

## Main results

* `FactorizationHomology.BoxesInOne.isWeakEquivalence_level_haveBound`
-/

open CategoryTheory Set InfinityCat
open Canon (IsWeakEquivalence ChainLevel)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))} {L : Set (RnBox n)}

namespace BoxesInOne

variable {𝒰 𝒱 : Set (Set (RnBox n))}

/-- **Enlarging the members gives weak equivalences of levels** if the finite sets of points in
boxes of one large member lie in boxes of one small member. -/
theorem isWeakEquivalence_level_of_points (hle : ∀ M ∈ 𝒰, ∃ N ∈ 𝒱, M ⊆ N)
    (h𝒰 : ∀ M ∈ 𝒰, IsLowerSet M) (h𝒱 : ∀ N ∈ 𝒱, IsLowerSet N)
    (honce : ∀ N ∈ 𝒱, ∀ b ∈ N, b.MeetsOnce S 𝒯)
    (h : ∀ N ∈ 𝒱, ∀ F : Set (Fin n → ℝ), F.Finite → (∀ x ∈ F, ∃ b ∈ N, x ∈ b.set) →
      ∃ M ∈ 𝒰, ∀ x ∈ F, ∃ b ∈ M, x ∈ b.set) (k : ℕ) :
    IsWeakEquivalence (nerveMap (ChainLevel.map (map hle)
      (keepsFlats_map (S := S) (𝒯 := 𝒯) hle) k)) :=
  isWeakEquivalence_map_level_of_flags hle h𝒰 h𝒱 fun _ =>
    BoxForest.isWeakEquivalence_keptInclusion hle h𝒰 h𝒱 honce
      (BoxForest.isWeakEquivalence_keptIn hle honce Prod.snd continuous_snd.continuousOn
        (fun _ _ _ _ _ _ => rfl) (fun _ => injOn_id _) (fun _ _ _ _ _ _ _ _ _ => Iff.rfl)
        (fun _ _ hc => hc) (fun _ _ hc => hc) fun c ⟨N, hN, hc⟩ =>
          let ⟨M, hM, h⟩ := h N hN (range c) (finite_range c) (by rintro _ ⟨r, rfl⟩; exact hc r)
          ⟨M, hM, fun r => h _ ⟨r, rfl⟩⟩)

theorem keepsFlats_iff_keepsFlats {s t : BoxesInOne 𝒰} (h : s ⟶ t) :
    keepsFlats S 𝒯 𝒰 h ↔ BoxesIn.KeepsFlats S 𝒯 s.1 t.1 := by
  have key (a b) : s.1.tuple.box a ≤ t.1.tuple.box b ↔ BoxesIn.index (leOfHom h) a = b :=
    ⟨BoxesIn.index_eq (leOfHom h), fun e => e ▸ BoxesIn.le_index (leOfHom h) a⟩
  simp only [BoxesIn.KeepsFlats, key]
  refine (keepsFlats_iff h).trans ⟨fun ⟨hb, hT⟩ b => ?_, fun H => ⟨⟨fun a a' e => ?_, fun b => ?_⟩,
    fun a => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hb.2 b
    exact ⟨a, fun a' => hb.1.eq_iff, hT a⟩
  · obtain ⟨c, hc, -⟩ := H (BoxesIn.index (leOfHom h) a')
    exact ((hc a).1 e).trans ((hc a').1 rfl).symm
  · obtain ⟨c, hc, -⟩ := H b
    exact ⟨c, (hc c).2 rfl⟩
  · obtain ⟨c, hc, hT⟩ := H (BoxesIn.index (leOfHom h) a)
    exact (hc a).1 rfl ▸ hT

/-- Isomorphisms of families renumber them and keep flats. -/
theorem keepsFlats_of_iso {s t : BoxesInOne 𝒰} (e : s ≅ t) : keepsFlats S 𝒯 𝒰 e.hom := by
  refine (keepsFlats_iff_keepsFlats e.hom).2 fun b => ?_
  obtain ⟨a, ha⟩ := leOfHom e.inv b
  obtain ⟨b', hb'⟩ := leOfHom e.hom a
  obtain rfl := t.1.eq_of_le le_rfl (ha.trans hb')
  have h := hb'.antisymm ha
  exact ⟨a, fun a' => ⟨fun h' => s.1.eq_of_le le_rfl (h'.trans h.ge), fun h' => h' ▸ h.le⟩,
    fun T _ hT => h ▸ hT⟩

/-- The two families of a pair. -/
abbrev families (p : BoxesInOne 𝒰 × BoxesInOne 𝒰) : Fin 2 → BoxesIn (univ : Set (RnBox n)) :=
  ![p.1.1, p.2.1]

section Cubes

variable {J : Type} [SmallCategory J] {j : J ⥤ BoxesInOne 𝒰 × BoxesInOne 𝒰}

/-- Pairs of families of disjoint boxes as families of disjoint boxes in two cubes. -/
def toCubes (hn : 1 ≤ n) (hj : ∀ x, ∃ M ∈ 𝒱, ∀ i a, (families (j.obj x) i).tuple.box a ∈ M) :
    J ⥤ BoxesInOne (inTwoCubes '' 𝒱) where
  obj x := ⟨BoxesIn.inCubes hn (families (j.obj x)), (hj x).elim fun M hM =>
    ⟨_, ⟨M, hM.1, rfl⟩, fun _ => ⟨_, _, hM.2 _ _, rfl⟩⟩⟩
  map {x y} f := homOfLE ((BoxesIn.inCubes_le_iff hn).2
    (Fin.forall_fin_two.2 ⟨leOfHom (j.map f).1, leOfHom (j.map f).2⟩))

variable (hn : 1 ≤ n) (hj : ∀ x, ∃ M ∈ 𝒱, ∀ i a, (families (j.obj x) i).tuple.box a ∈ M)

theorem keepsFlats_toCubes_iff ⦃x y : J⦄ (f : x ⟶ y) :
    ((keepsFlats S 𝒯 𝒰).prod (keepsFlats S 𝒯 𝒰)).inverseImage j f ↔
      keepsFlats (cubeMarks S) 𝒯 _ ((toCubes hn hj).map f) :=
  ((and_congr (keepsFlats_iff_keepsFlats _) (keepsFlats_iff_keepsFlats _)).trans
    (Fin.forall_fin_two (p := fun i => BoxesIn.KeepsFlats S 𝒯
      (families (j.obj x) i) (families (j.obj y) i))).symm).trans
    ((BoxesIn.keepsFlats_inCubes_iff hn).symm.trans
      (keepsFlats_iff_keepsFlats ((toCubes hn hj).map f)).symm)

/-- Pairs of families in one member are equivalent to families in two cubes. -/
theorem isEquivalence_toCubes [j.Full] [j.Faithful]
    (hj' : ∀ p, (∃ M ∈ 𝒱, ∀ i a, (families p i).tuple.box a ∈ M) → ∃ x, j.obj x = p)
    (hle : ∀ M ∈ 𝒱, ∃ N ∈ 𝒰, M ⊆ N) : (toCubes hn hj).IsEquivalence where
  faithful := ⟨fun _ => j.map_injective (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  full := ⟨fun f =>
    have h := Fin.forall_fin_two.1 ((BoxesIn.inCubes_le_iff hn).1 (leOfHom f))
    ⟨j.preimage (homOfLE h.1, homOfLE h.2), Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨_, ⟨M, hM, rfl⟩, hx⟩ := x.2
    obtain ⟨q, hq, h, h'⟩ := BoxesIn.exists_inCubes hn hx
    obtain ⟨N, hN, hMN⟩ := hle M hM
    have hqN (i) : ∃ N ∈ 𝒰, ∀ a, (q i).tuple.box a ∈ N := ⟨N, hN, fun a => hMN (hq i a)⟩
    have e : families (⟨q 0, hqN 0⟩, ⟨q 1, hqN 1⟩) = q := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    obtain ⟨y, hy⟩ := hj' (⟨q 0, hqN 0⟩, ⟨q 1, hqN 1⟩)
      ⟨M, hM, Fin.forall_fin_two.2 ⟨hq 0, hq 1⟩⟩
    have ey : ((toCubes hn hj).obj y).1 = BoxesIn.inCubes hn q :=
      congrArg (BoxesIn.inCubes hn) ((congrArg families hy).trans e)
    exact ⟨y, ⟨⟨homOfLE (ey.trans_le h), homOfLE (h'.trans_eq ey.symm), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩⟩⟩

end Cubes

/-- The pairs of families of disjoint boxes that refine one family. -/
def haveBound (𝒰 : Set (Set (RnBox n))) : ObjectProperty (BoxesInOne 𝒰 × BoxesInOne 𝒰) :=
  fun p => ∃ v, p.1 ≤ v ∧ p.2 ≤ v

/-- **The pairs of families of disjoint boxes in an open set that refine one family** have the
same levels as all pairs. -/
theorem isWeakEquivalence_level_haveBound (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (k : ℕ) :
    IsWeakEquivalence (nerveMap (ChainLevel.map (haveBound {boxesInside L U}).ι
      (W := ((keepsFlats S 𝒯 {boxesInside L U}).prod
        (keepsFlats S 𝒯 {boxesInside L U})).inverseImage (haveBound {boxesInside L U}).ι)
      (W' := (keepsFlats S 𝒯 {boxesInside L U}).prod (keepsFlats S 𝒯 {boxesInside L U}))
      (fun _ _ _ h => h) k)) := by
  have hlow := hL.lower_inside U
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have h (p) : haveBound {boxesInside L U} p := by
      by_cases h : IsEmpty (Fin p.1.1.tuple.card)
      · exact ⟨p.2, fun a => h.elim a, le_rfl⟩
      · rw [not_isEmpty_iff] at h
        exact ⟨p.1, le_rfl, fun _ => ⟨h.some, fun d => d.elim0⟩⟩
    have : (haveBound {boxesInside L U}).ι.EssSurj := ⟨fun p => ⟨⟨p, h p⟩, ⟨Iso.refl _⟩⟩⟩
    have : (haveBound {boxesInside L U}).ι.IsEquivalence := { }
    have := ChainLevel.isEquivalence_map (haveBound {boxesInside L U}).ι
      (W := ((keepsFlats S 𝒯 {boxesInside L U}).prod
        (keepsFlats S 𝒯 {boxesInside L U})).inverseImage (haveBound {boxesInside L U}).ι)
      (W' := (keepsFlats S 𝒯 {boxesInside L U}).prod (keepsFlats S 𝒯 {boxesInside L U}))
      (fun _ _ _ => Iff.rfl) (fun _ _ e =>
        ⟨keepsFlats_of_iso ((CategoryTheory.Prod.fst _ _).mapIso e),
          keepsFlats_of_iso ((CategoryTheory.Prod.snd _ _).mapIso e)⟩) k
    exact Canon.isWeakEquivalence_nerveMap _
  let j := (haveBound {boxesInside L U}).ι
  let 𝒱 : Set (Set (RnBox n)) :=
    range fun v : BoxesInOne {boxesInside L U} => {b | ∃ a, b ≤ v.1.tuple.box a}
  have h𝒱 : ∀ M ∈ 𝒱, M ⊆ boxesInside L U := by
    rintro _ ⟨⟨v, _, rfl, hv⟩, rfl⟩ b ⟨a, ha⟩
    exact hlow ha (hv a)
  have hbound (p) : haveBound {boxesInside L U} p ↔
      ∃ M ∈ 𝒱, ∀ i a, (families p i).tuple.box a ∈ M := by
    simp only [𝒱, exists_range_iff, Fin.forall_fin_two]
    exact Iff.rfl
  have h₁ (x) : ∃ M ∈ 𝒱, ∀ i a, (families (j.obj x) i).tuple.box a ∈ M := (hbound _).1 x.2
  have h₂ (p) : ∃ M ∈ ({boxesInside L U} : Set _), ∀ i a,
      (families ((𝟭 (BoxesInOne {boxesInside L U} × _)).obj p) i).tuple.box a ∈ M := by
    obtain ⟨⟨s, _, rfl, hs⟩, ⟨t, _, rfl, ht⟩⟩ := p
    exact ⟨_, rfl, Fin.forall_fin_two.2 ⟨hs, ht⟩⟩
  have hle : ∀ M ∈ inTwoCubes '' 𝒱, ∃ N ∈ inTwoCubes '' {boxesInside L U}, M ⊆ N := by
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨_, ⟨_, rfl, rfl⟩, inTwoCubes_mono (h𝒱 M hM)⟩
  have := isEquivalence_toCubes hn h₁ (fun p hp => ⟨⟨p, (hbound p).2 hp⟩, rfl⟩)
    fun M hM => ⟨_, rfl, h𝒱 M hM⟩
  have := isEquivalence_toCubes hn h₂ (fun p hp => ⟨p, rfl⟩) fun M hM => ⟨M, hM, subset_rfl⟩
  have key := isWeakEquivalence_level_of_points (S := cubeMarks S) (𝒯 := 𝒯) hle ?_ ?_ ?_ ?_ k
  · let Φ₁ := ChainLevel.map (toCubes hn h₁)
      (fun _ _ f => (keepsFlats_toCubes_iff (S := S) (𝒯 := 𝒯) hn h₁ f).1) k
    let Φ₂ := ChainLevel.map (toCubes hn h₂) (W := (keepsFlats S 𝒯 _).prod (keepsFlats S 𝒯 _))
      (fun _ _ f => (keepsFlats_toCubes_iff (S := S) (𝒯 := 𝒯) hn h₂ f).1) k
    have : Φ₁.IsEquivalence := ChainLevel.isEquivalence_map _
      (keepsFlats_toCubes_iff hn h₁) (fun _ _ => keepsFlats_of_iso) k
    have : Φ₂.IsEquivalence := ChainLevel.isEquivalence_map _
      (keepsFlats_toCubes_iff hn h₂) (fun _ _ => keepsFlats_of_iso) k
    have e : ChainLevel.map j (W := ((keepsFlats S 𝒯 _).prod (keepsFlats S 𝒯 _)).inverseImage j)
        (fun _ _ _ h => h) k ⋙ Φ₂ = Φ₁ ⋙ ChainLevel.map (map hle) (keepsFlats_map hle) k :=
      CategoryTheory.Functor.ext (fun z => congrArg WideSubcategory.mk
        (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Subsingleton.elim _ _)))
        fun _ _ _ => Subsingleton.elim _ _
    exact Canon.isWeakEquivalence_nerveMap_of_square e key
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact isLowerSet_inTwoCubes fun b c h ⟨a, ha⟩ => ⟨a, h.trans ha⟩
  · rintro _ ⟨_, rfl, rfl⟩
    exact isLowerSet_inTwoCubes hlow
  · rintro _ ⟨_, rfl, rfl⟩ _ ⟨i, b, hb, rfl⟩
    exact (honce b hb.1).cubeBox i.2
  · rintro _ ⟨_, rfl, rfl⟩ F hF h
    let F' : Set (Fin n → ℝ) := ⋃ i : Fin 2, (fun x d => slab i (x d)) ⁻¹' F
    obtain ⟨v, hv⟩ := BoxesIn.exists_subset_span hL hU (F := F' ∩ U) (Finite.inter_of_left
      (finite_iUnion fun i : Fin 2 => hF.preimage fun x _ y _ e => funext fun d =>
        (strictMono_slab i).injective (congrFun e d)) _) inter_subset_right
    refine ⟨_, ⟨_, ⟨⟨(BoxesIn.map (subset_univ _)).obj v, _, rfl, v.mem⟩, rfl⟩, rfl⟩,
      fun x hx => ?_⟩
    obtain ⟨_, ⟨i, b, hb, rfl⟩, hxb⟩ := h x hx
    rw [set_cubeBox] at hxb
    obtain ⟨y, hy, rfl⟩ := hxb
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hv ⟨mem_iUnion.2 ⟨i, hx⟩, hb.2 hy⟩)
    exact ⟨_, ⟨i, _, ⟨a, le_rfl⟩, rfl⟩, set_cubeBox i _ ▸ mem_image_of_mem _ ha⟩

end BoxesInOne

end FactorizationHomology
