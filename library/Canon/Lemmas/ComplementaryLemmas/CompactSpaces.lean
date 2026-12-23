/-
Maps from a compact space to the colimit of a sequence of h-cofibrations.
-/
import Canon.Topology.Category.CompactlyGenerated.Diagonal
import Canon.Topology.Homotopy.HCofibration
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Compact spaces and sequences of h-cofibrations

An h-cofibration of spaces with closed points is an embedding, so the stages of a sequence of
h-cofibrations embed into its colimit.  A compact subset of the colimit lies in a stage.  Hence maps
out of a compact space commute with the colimit.  Maps out of an infinite discrete space do not.

## Main results

* `ComplementaryLemmas.weakHausdorffSpace_iff_isClosed`: a compactly generated space is weak Hausdorff
  exactly if two families of maps to it, over a compact Hausdorff space, agree on a closed set.
* `ComplementaryLemmas.preservesColimit_coyoneda_of_compactSpace`: maps out of a compact space.
* `ComplementaryLemmas.exists_not_preservesColimit_coyoneda`: maps out of an infinite discrete space.
-/

universe u

open CategoryTheory Limits MonoidalCategory Topology
open scoped MonoidalLeftAction unitInterval

namespace ComplementaryLemmas

/-! ### Weak Hausdorff spaces -/

/-- **Weak Hausdorff spaces.**  A compactly generated space is weak Hausdorff exactly if two
families of maps to it, over a compact Hausdorff space, agree on a closed set. -/
theorem weakHausdorffSpace_iff_isClosed (Y : TopCat.{u}) [UCompactlyGeneratedSpace.{u} Y] :
    WeakHausdorffSpace.{u} Y ↔ ∀ (X K : TopCat.{u}) [CompactSpace K] [T2Space K]
      (f g : C(K × X, Y)), IsClosed {k | ∀ x, f (k, x) = g (k, x)} := by
  refine ⟨fun _ X K _ _ f g ↦ ?_,
    fun h ↦ ⟨fun K g ↦ UCompactlyGeneratedSpace.isClosed fun L f ↦ ?_⟩⟩
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ KTop.isClosed_eq_of_wh (CompHaus.of K)
      (f.comp ⟨fun k ↦ (k, x), by fun_prop⟩) (g.comp ⟨fun k ↦ (k, x), by fun_prop⟩)
  · have hS : IsClosed {p : K × L | g p.1 = f p.2} := by
      have := h (.of PUnit) (.of (K × L))
        ⟨fun p ↦ g p.1.1, by fun_prop⟩ ⟨fun p ↦ f p.1.2, by fun_prop⟩
      simpa using this
    have e : f ⁻¹' Set.range g = Prod.snd '' {p : K × L | g p.1 = f p.2} := by
      ext l
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k, l), hk, rfl⟩, fun ⟨⟨k, _⟩, hk, hl⟩ ↦ ⟨k, hl ▸ hk⟩⟩
    exact e ▸ (hS.isCompact.image continuous_snd).isClosed

/-- The points of a space are closed if two families of maps to it, over a compact Hausdorff space,
agree on a closed set: otherwise there are points `y ≠ z` such that the map from the unit interval
with value `z` at `0` and `y` elsewhere is continuous. -/
theorem t1Space_of_isClosed {Y : TopCat.{u}} (hY : ∀ (X K : TopCat.{u}) [CompactSpace K] [T2Space K]
    (f g : C(K × X, Y)), IsClosed {k | ∀ x, f (k, x) = g (k, x)}) : T1Space Y := by
  classical
  refine ⟨fun y ↦ isClosed_of_closure_subset fun z hz ↦ by_contra fun hzy ↦ ?_⟩
  have hs : IsOpen {p : ULift.{u} I × PUnit.{u + 1} | p.1.down ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have h := hY (.of PUnit) (.of (ULift I))
    ⟨_, hs.continuous_piecewise_of_specializes continuous_const continuous_const
      fun _ ↦ specializes_iff_mem_closure.2 hz⟩ (.const _ y)
  have h' : IsClosed ({0}ᶜ : Set I) := by
    convert h.preimage continuous_uliftUp using 1
    ext t
    by_cases ht : t = 0
    · simpa [ht] using hzy
    · simp [ht]
  rcases isClopen_iff.1 (⟨isClosed_singleton, isClosed_compl_iff.1 h'⟩ : IsClopen ({0} : Set I))
    with h₀ | h₀
  · exact Set.singleton_ne_empty _ h₀
  · exact one_ne_zero (h₀ ▸ Set.mem_univ (1 : I) : (1 : I) ∈ ({0} : Set I))

/-! ### Sequences of h-cofibrations -/

/-- An h-cofibration of spaces is inducing: an open set `U` of the source gives a homotopy to the
Sierpinski space, which starts at the constant map and is the indicator of `U` at positive
times. -/
theorem isInducing_of_isHCofibration {A X : TopCat.{u}} {i : A ⟶ X}
    (hi : CategoryTheory.IsHCofibration i) : IsInducing i := by
  refine ⟨le_antisymm i.hom.continuous.le_induced fun U hU ↦ ?_⟩
  have hU' : IsOpen {p : ULift.{u} I × A | p.1.down ≠ 0 ∧ p.2 ∈ U} :=
    (isOpen_ne.preimage (by fun_prop)).inter (hU.preimage continuous_snd)
  obtain ⟨h', hh', -⟩ := hi (Y := .of (ULift Prop)) (TopCat.const (.up False))
    (TopCat.ofHom ⟨_, continuous_uliftUp.comp (isOpen_iff_continuous_mem.1 hU')⟩)
    (TopCat.ext fun a ↦ congrArg ULift.up (eq_false fun h ↦ h.1 rfl))
  have hV : Continuous fun x : X ↦ (h'.hom (ULift.up (1 : I), x)).down :=
    continuous_uliftDown.comp (h'.hom.continuous.comp (by fun_prop))
  refine ⟨{x | (h'.hom (ULift.up (1 : I), x)).down}, isOpen_iff_continuous_mem.2 hV, ?_⟩
  ext a
  have := congrArg ULift.down (ConcreteCategory.congr_hom hh' (ULift.up (1 : I), a))
  exact (iff_of_eq this).trans (and_iff_right one_ne_zero)

/-- The stages of a sequence of inducing maps have the topology induced from the colimit: an open
set of a stage is extended to the later stages one by one. -/
theorem isInducing_ι {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ n : ℕ, IsInducing (F.map (homOfLE n.le_succ))) (n : ℕ) : IsInducing (c.ι.app n) := by
  refine ⟨le_antisymm (c.ι.app n).hom.continuous.le_induced fun U hU ↦ ?_⟩
  have hex (k : ℕ) (V : {V : Set (F.obj (n + k)) // IsOpen V}) :
      ∃ W : {W : Set (F.obj (n + (k + 1))) // IsOpen W},
        F.map (homOfLE (n + k).le_succ) ⁻¹' W.1 = V.1 := by
    obtain ⟨W, hW, h⟩ := (hF (n + k)).isOpen_iff.1 V.2
    exact ⟨⟨W, hW⟩, h⟩
  choose next hnext using hex
  let V (k : ℕ) : {V : Set (F.obj (n + k)) // IsOpen V} := Nat.rec ⟨U, hU⟩ next k
  have hV (k : ℕ) : F.map (homOfLE (n + k).le_succ) ⁻¹' (V (k + 1)).1 = (V k).1 := hnext k (V k)
  have hVU (k : ℕ) : F.map (homOfLE (n.le_add_right k)) ⁻¹' (V k).1 = U := by
    induction k with
    | zero => exact congrArg (fun f : F.obj n ⟶ F.obj n ↦ f ⁻¹' U) (F.map_id n)
    | succ k ih =>
      rw [← ih, ← hV k, ← Set.preimage_comp, ← TopCat.coe_comp, ← F.map_comp]
      rfl
  let φ (m : ℕ) : F.obj m ⟶ TopCat.of (ULift.{u} Prop) := TopCat.ofHom
    ⟨fun x ↦ .up (F.map (homOfLE (m.le_add_left n)) x ∈ (V m).1), continuous_uliftUp.comp
      (isOpen_iff_continuous_mem.1 ((V m).2.preimage (F.map _).hom.continuous))⟩
  have hφ (m : ℕ) : F.map (homOfLE m.le_succ) ≫ φ (m + 1) = φ m ≫ 𝟙 _ := by
    have e : F.map (homOfLE m.le_succ) ≫ F.map (homOfLE ((m + 1).le_add_left n)) =
        F.map (homOfLE (m.le_add_left n)) ≫ F.map (homOfLE (n + m).le_succ) := by
      rw [← F.map_comp, ← F.map_comp]
      rfl
    refine TopCat.ext fun x ↦ congrArg ULift.up (propext ?_)
    rw [← hV m]
    exact iff_of_eq (congrArg (· ∈ (V (m + 1)).1) (ConcreteCategory.congr_hom e x))
  let s : Cocone F := ⟨.of (ULift.{u} Prop), NatTrans.ofSequence φ hφ⟩
  refine ⟨{z | (hc.desc s z).down}, isOpen_iff_continuous_mem.2
    (continuous_uliftDown.comp (hc.desc s).hom.continuous), ?_⟩
  rw [← hVU n]
  ext x
  exact iff_of_eq (congrArg ULift.down (ConcreteCategory.congr_hom (hc.fac s n) x))

/-- A compact subset of the colimit of a sequence lies in a stage, if the stages have closed points
and inject into the colimit: otherwise it contains an infinite sequence of points, all of whose
subsets are closed. -/
theorem exists_subset_range_ι {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
    [∀ n, T1Space (F.obj n)] (hF : ∀ n, Function.Injective (c.ι.app n)) {C : Set c.pt}
    (hC : IsCompact C) : ∃ n, C ⊆ Set.range (c.ι.app n) := by
  have hle {j k : ℕ} (hjk : j ≤ k) (y : F.obj j) : c.ι.app j y ∈ Set.range (c.ι.app k) :=
    ⟨_, ConcreteCategory.congr_hom (c.w (homOfLE hjk)) y⟩
  by_contra! h
  choose x hxC hx using fun n ↦ Set.not_subset.1 (h n)
  have hcl (k : ℕ) : IsClosed (x '' Set.Ici k) := by
    refine (TopCat.isClosed_iff_of_isColimit _ hc _).2 fun j ↦
      (((Set.finite_Iio j).image x).preimage (hF j).injOn |>.subset ?_).isClosed
    rintro y ⟨m, -, hm⟩
    exact ⟨m, not_le.1 fun hjm ↦ hx m (hm ▸ hle hjm y), hm⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ x '' Set.Ici k) (fun k ↦ Set.image_mono (Set.Ici_subset_Ici.2 k.le_succ))
    (fun k ↦ ⟨x k, k, le_refl k, rfl⟩)
    (hC.of_isClosed_subset (hcl 0) (Set.image_subset_iff.2 fun k _ ↦ hxC k)) hcl
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep F hc p
  obtain ⟨m, hm, hmp⟩ := Set.mem_iInter.1 hp j
  exact hx m (hmp ▸ hle hm y)

/-- **Compact spaces.**  Maps out of a compact space commute with the colimit of a sequence of
h-cofibrations between spaces with closed points. -/
theorem preservesColimit_coyoneda_of_compactSpace (K : TopCat.{u}) [CompactSpace K]
    {F : ℕ ⥤ TopCat.{u}} (hF : ∀ n : ℕ, CategoryTheory.IsHCofibration (F.map (homOfLE n.le_succ)))
    [∀ n, T1Space (F.obj n)] : PreservesColimit F (coyoneda.obj (Opposite.op K)) := by
  refine ⟨fun {c} hc ↦ ⟨?_⟩⟩
  have hι (n : ℕ) : IsEmbedding (c.ι.app n) :=
    (isInducing_ι hc (fun n ↦ isInducing_of_isHCofibration (hF n)) n).isEmbedding
  refine Types.FilteredColimit.isColimitOf' _ _ (fun f ↦ ?_) fun n f g hfg ↦ ⟨n, 𝟙 n, ?_⟩
  · obtain ⟨n, hn⟩ := exists_subset_range_ι hc (fun n ↦ (hι n).injective)
      (isCompact_range (f : K ⟶ c.pt).hom.continuous)
    choose g hg using fun a ↦ hn ⟨a, rfl⟩
    have hg' : Continuous g :=
      (hι n).continuous_iff.2 ((funext hg : _ ∘ g = _) ▸ (f : K ⟶ c.pt).hom.continuous)
    exact ⟨n, TopCat.ofHom ⟨g, hg'⟩, TopCat.ext fun a ↦ (hg a).symm⟩
  · exact congrArg _ (TopCat.ext fun a ↦ (hι n).injective (ConcreteCategory.congr_hom hfg a))

/-- An injective map to a discrete space is an h-cofibration: a homotopy is extended by the
constant homotopy on the complement of the image. -/
theorem isHCofibration_of_injective {A X : TopCat.{u}} [DiscreteTopology X] {i : A ⟶ X}
    (hi : Function.Injective i) : CategoryTheory.IsHCofibration i := by
  classical
  intro Y f h hh
  have hc : Continuous fun p : ULift.{u} I × X ↦
      if hp : ∃ a, i a = p.2 then h.hom (p.1, hp.choose) else f p.2 := by
    refine continuous_prod_of_discrete_right.2 fun x ↦ ?_
    by_cases hx : ∃ a, i a = x
    · simp only [hx, dite_true]
      exact h.hom.continuous.comp (continuous_id.prodMk (continuous_const (y := hx.choose)))
    · simpa only [hx, dite_false] using continuous_const
  refine ⟨TopCat.ofHom ⟨_, hc⟩, TopCat.ext fun ⟨t, a⟩ ↦ ?_, TopCat.ext fun x ↦ ?_⟩
  · have ha : ∃ b, i b = i a := ⟨a, rfl⟩
    exact (dif_pos ha).trans (congrArg (fun b ↦ h.hom (t, b)) (hi ha.choose_spec))
  · by_cases hx : ∃ a, i a = x
    · obtain ⟨a, rfl⟩ := hx
      have ha : ∃ b, i b = i a := ⟨a, rfl⟩
      exact (dif_pos ha).trans ((ConcreteCategory.congr_hom hh _).trans (congrArg f ha.choose_spec))
    · exact dif_neg hx

/-- **Discrete spaces.**  Maps out of an infinite discrete space do not commute with the colimit of
the sequence of the discrete spaces `{0, …, n}`. -/
theorem exists_not_preservesColimit_coyoneda (K : TopCat.{u}) [DiscreteTopology K] [Infinite K] :
    ∃ F : ℕ ⥤ TopCat.{u}, (∀ n, DiscreteTopology (F.obj n)) ∧
      (∀ n : ℕ, Function.Injective (F.map (homOfLE n.le_succ))) ∧
        ¬ PreservesColimit F (coyoneda.obj (Opposite.op K)) := by
  let F : ℕ ⥤ TopCat.{u} :=
    { obj n := .of {m : ULift.{u} ℕ // m.down ≤ n}
      map h := TopCat.ofHom ⟨fun m ↦ ⟨m.1, m.2.trans (leOfHom h)⟩, continuous_of_discreteTopology⟩ }
  let c : Cocone F := ⟨.of (ULift.{u} ℕ),
    { app n := TopCat.ofHom ⟨Subtype.val, continuous_of_discreteTopology⟩ }⟩
  have hc : IsColimit c :=
    { desc s := TopCat.ofHom ⟨fun m ↦ s.ι.app m.down ⟨m, le_rfl⟩, continuous_of_discreteTopology⟩
      fac s n := TopCat.ext fun m ↦
        (ConcreteCategory.congr_hom (s.w (homOfLE m.2)) ⟨m.1, le_rfl⟩).symm
      uniq s f hf := TopCat.ext fun m ↦ ConcreteCategory.congr_hom (hf m.down) ⟨m, le_rfl⟩ }
  refine ⟨F, fun n ↦ inferInstanceAs (DiscreteTopology {m : ULift.{u} ℕ // m.down ≤ n}),
    fun n a b h ↦ Subtype.ext (Subtype.ext_iff.1 h :), fun _ ↦ ?_⟩
  let q : K ⟶ c.pt := TopCat.ofHom
    ⟨fun k ↦ .up (Function.invFun (Infinite.natEmbedding K) k), continuous_of_discreteTopology⟩
  obtain ⟨n, g, hg⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (Opposite.op K)) hc) q
  have h : (g.hom (Infinite.natEmbedding K (n + 1))).1.down = n + 1 :=
    (congrArg ULift.down (ConcreteCategory.congr_hom hg _)).trans
      (Function.leftInverse_invFun (Infinite.natEmbedding K).injective (n + 1))
  exact n.not_succ_le_self (h.ge.trans (g.hom _).2)

end ComplementaryLemmas
