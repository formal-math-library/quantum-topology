/-
Open disks in the members of a cover model the families modelled by covers.
-/
import Canon.HomologyTheories.Proofs.Sifted.DiskShrinking
import Canon.HomologyTheories.Proofs.Sifted.EmbeddingSpace
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiscCover

/-!
# Disks in the members of a cover

A monotone family of simplicial subsets `A V`, indexed by the open subsets `V` of a space, is
modelled by covers if its value at an open subset `U` is modelled by every index of open subsets
of `U` that contains each finite subset of `U` and whose members containing a given set have
weakly contractible nerve.  The embeddings of a shrinkable space with image in `V` are such a
family, and so are pairs of them.  For such a family, let `𝒟` be a class of open subsets, its
disks, such that each disk has a basis of disks for its finite subsets that is closed under
intersection, and finitely many points of a member of a family `𝒰` lie in a disk inside it.  If
each finite set lies in a member of `𝒰`, the disks inside the members model the whole of `A`.
The disks need not be closed under intersection, so the index is exchanged twice: with the open
subsets inside a disk and inside a member, and with the basis of such a disk.

## Main results

* `HomologyTheories.isWeakEquivalence_toUnion_rangeUp_cover`: embeddings are modelled by covers.
* `HomologyTheories.isWeakEquivalence_toUnion_part`: the disks inside an open subset of a disk.
* `HomologyTheories.isWeakEquivalence_snd_disks`: the disks in the members of a cover.
* `HomologyTheories.isWeakEquivalence_snd_diskUnions`: in a space with charts, the open subsets
  homeomorphic to disjoint unions of copies of `ℝ^n` in the members of a cover.
* `HomologyTheories.isWeakEquivalence_snd_rangeUp_diskUnions`: this for embeddings.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Limits TopologicalSpace
open CartesianMonoidalCategory (fst snd)

universe u

noncomputable section

namespace HomologyTheories

open FactorizationHomology

variable {D M : Type u} [TopologicalSpace D] [TopologicalSpace M]

section Members

variable (B : Set (Opens M))

/-- The member at a vertex of the nerve of a family of open subsets. -/
abbrev memberAt (t : (nerve (ULift.{u + 1} B)) _⦋0⦌) : Set M :=
  ((t.obj 0).down.1 : Set M)

/-- The members grow along the edges of the nerve of their family. -/
theorem memberAt_mono (e : (nerve (ULift.{u + 1} B)) _⦋1⦌) :
    memberAt B ((nerve (ULift.{u + 1} B)).δ 1 e) ⊆
      memberAt B ((nerve (ULift.{u + 1} B)).δ 0 e) := by
  exact (leOfHom (e.map' 0 1) : e.obj 0 ≤ e.obj 1)

variable {B} (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)

include hinf in
/-- The members containing a set form a weakly contractible part of the index. -/
theorem isWeakEquivalence_terminal_membersContaining {P : Set M}
    (hP : ∃ V ∈ B, P ⊆ (V : Set M)) :
    Canon.IsWeakEquivalence (terminal.from
      ((nerve (ULift.{u + 1} B)).fullSubcomplex_o fun t => P ⊆ memberAt B t : SSet.{u + 1})) := by
  obtain ⟨V₀, hV₀, hPV₀⟩ := hP
  exact SSet.isWeakEquivalence_terminal_nerve_part
    (fun a : ULift.{u + 1} B => P ⊆ (a.down.1 : Set M))
    (fun a => ⟨⟨a.down.1 ⊓ V₀, hinf _ a.down.2 _ hV₀⟩⟩) ⟨⟨V₀, hV₀⟩⟩ hPV₀
    (fun a ha => ⟨subset_inter ha hPV₀, show a.down.1 ⊓ V₀ ≤ a.down.1 from inf_le_left,
      show a.down.1 ⊓ V₀ ≤ V₀ from inf_le_right⟩)
    fun a b _ _ hab => show a.down.1 ⊓ V₀ ≤ b.down.1 ⊓ V₀ from inf_le_inf_right V₀ hab

end Members

section Embeddings

variable [LocallyCompactSpace D] {C : Set D} (hCf : C.Finite)
  (hC : ∀ W : Set D, IsOpen W → C ⊆ W →
    ∃ φ : C(unitInterval, Emb D D), φ 0 = Emb.id D ∧
      (∀ t, ∀ x ∈ C, φ t x = x) ∧ range (φ 1 : D → D) ⊆ W)

include hCf hC in
/-- The embeddings with image in the members model those with image in an open subset if the
members contain each finite subset of it and the members containing a given set have weakly
contractible nerve. -/
theorem isWeakEquivalence_toUnion_rangeUp_cover {T : SSet.{u + 1}} (W : T _⦋0⦌ → Opens M)
    (hmono : ∀ e : T _⦋1⦌, W (T.δ 1 e) ≤ W (T.δ 0 e)) (U : Opens M) (hsub : ∀ t, W t ≤ U)
    (hfin : ∀ P : Set M, P.Finite → P ⊆ U → ∃ t, P ⊆ (W t : Set M))
    (hcontr : ∀ P : Set M, (∃ t, P ⊆ (W t : Set M)) → Canon.IsWeakEquivalence
      (terminal.from (T.fullSubcomplex_o fun t ↦ P ⊆ (W t : Set M) : SSet.{u + 1}))) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (fun t ↦ TopCat.singPart (embTop D M) (rangeUp D (W t : Set M)))
      (TopCat.singPart (embTop D M) (rangeUp D (U : Set M)))
      fun t ↦ TopCat.singPart_mono (rangeUp_mono (hsub t))) := by
  let A := fun V : Set M ↦ TopCat.singPart (embTop D M) (embsMapping D C V)
  let B := fun V : Set M ↦ TopCat.singPart (embTop D M) (rangeUp D V)
  have hAB : ∀ V : Set M, B V ≤ A V := fun V ↦
    TopCat.singPart_mono (rangeUp_subset_embsMapping C V)
  refine isWeakEquivalence_toUnion_of_map (F := fun t ↦ A (W t)) (g := 𝟙 _) (L := A U)
    (fun t ↦ hAB _) (fun e ↦ TopCat.singPart_mono (rangeUp_mono (hmono e)))
    (fun e ↦ TopCat.singPart_mono (embsMapping_mono (hmono e))) _
    (fun t ↦ TopCat.singPart_mono (embsMapping_mono (hsub t))) (Subfunctor.homOfLe (hAB U)) rfl
    (fun t ↦ isWeakEquivalence_singPart_rangeUp hC (W t).2)
    (isWeakEquivalence_singPart_rangeUp hC U.2)
    (TopCat.isWeakEquivalence_toUnion_singPart_cover _ _ _
      (fun t ↦ embsMapping_mono (hsub t)) (fun t ↦ isOpen_embsMapping hCf (W t).2)
      (fun e he ↦ ?_) fun K _ hK ↦ ?_)
  · obtain ⟨t, ht⟩ := hfin _ (hCf.image (e.down : D → M)) (image_subset_iff.2 he)
    exact ⟨t, fun z hz ↦ ht ⟨z, hz, rfl⟩⟩
  · let P : Set M := ⋃ e ∈ K, (e.down : D → M) '' C
    have hiff : ∀ V : Set M, P ⊆ V ↔ K ⊆ embsMapping D C V := fun V ↦
      ⟨fun h e he x hx ↦ h (mem_biUnion he ⟨x, hx, rfl⟩),
        fun h ↦ iUnion₂_subset fun e he ↦ image_subset_iff.2 (h he)⟩
    obtain ⟨t, ht⟩ := hK
    have h := hcontr P ⟨t, (hiff _).2 ht⟩
    rw [funext fun t : T _⦋0⦌ ↦ propext (hiff (W t : Set M))] at h
    exact h

end Embeddings

section Generic

variable {K : SSet.{u + 1}} {A : Opens M → K.Subcomplex}
  {hAmono : ∀ {V W : Opens M}, V ≤ W → A V ≤ A W}
  (hA : ∀ {T : SSet.{u + 1}} (W : T _⦋0⦌ → Opens M),
    (∀ e : T _⦋1⦌, W (T.δ 1 e) ≤ W (T.δ 0 e)) → ∀ (U : Opens M) (hsub : ∀ t, W t ≤ U),
      (∀ P : Set M, P.Finite → P ⊆ U → ∃ t, P ⊆ (W t : Set M)) →
      (∀ P : Set M, (∃ t, P ⊆ (W t : Set M)) → Canon.IsWeakEquivalence
        (terminal.from (T.fullSubcomplex_o fun t ↦ P ⊆ (W t : Set M) : SSet.{u + 1}))) →
      Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (fun t ↦ A (W t)) (A U)
        fun t ↦ hAmono (hsub t)))
  {S : Type (u + 1)} [Preorder S] {W : S → Opens M} (hord : ∀ a b, W a ≤ W b ↔ a ≤ b)

include hA hord in
/-- If the members of a part of the index are closed under intersection and contain each finite
subset of an open subset, they model the value of the family at that open subset. -/
theorem isWeakEquivalence_toUnion_meets (hmeet : ∀ a b, ∃ c, W c = W a ⊓ W b)
    (Q : S → Prop) (hQinf : ∀ a c, Q a → c ≤ a → Q c) (U : Opens M)
    (hsub : ∀ t : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ Q (t.obj 0) : SSet.{u + 1}) _⦋0⦌, W (t.1.obj 0) ≤ U)
    (hfin : ∀ P : Set M, P.Finite → P ⊆ U → ∃ a, Q a ∧ P ⊆ (W a : Set M)) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (T := ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ Q (t.obj 0) : SSet.{u + 1}))
      (fun t ↦ A (W (t.1.obj 0))) (A U)
      fun t ↦ hAmono (hsub t)) := by
  refine hA
    (T := ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ Q (t.obj 0) : SSet.{u + 1}))
    (fun t ↦ W (t.1.obj 0)) (fun e ↦ (hord _ _).2 (leOfHom (e.1.map' 0 1))) U hsub
    (fun P hP hPU ↦ ?_) fun P ht ↦ ?_
  · obtain ⟨a, ha, hPa⟩ := hfin P hP hPU
    exact ⟨⟨nerveEquiv.symm a, fun _ ↦ ha⟩, hPa⟩
  · obtain ⟨t, ht⟩ := ht
    choose c hce using fun a ↦ hmeet a (t.1.obj 0)
    refine SSet.isWeakEquivalence_terminal_nerve_part_part Q (fun a ↦ P ⊆ (W a : Set M)) c
      (t.1.obj 0) ⟨t.2 0, ht⟩ (fun a ha hPa ↦ ⟨?_, ?_, ?_, ?_⟩) fun a b _ _ _ _ hab ↦ ?_
    · exact hQinf a _ ha ((hord _ _).1 ((hce a).trans_le inf_le_left))
    · rw [hce a]
      exact subset_inter hPa ht
    · exact (hord _ _).1 ((hce a).trans_le inf_le_left)
    · exact (hord _ _).1 ((hce a).trans_le inf_le_right)
    · refine (hord _ _).1 ?_
      rw [hce a, hce b]
      exact inf_le_inf_right _ ((hord _ _).2 hab)

include hA hord in
/-- If the members are closed under intersection and contain each finite subset of an open
subset, they model the value of the family at that open subset. -/
theorem isWeakEquivalence_toUnion_nerve (hmeet : ∀ a b, ∃ c, W c = W a ⊓ W b)
    (U : Opens M) (hsub : ∀ a, W a ≤ U)
    (hfin : ∀ P : Set M, P.Finite → P ⊆ U → ∃ a, P ⊆ (W a : Set M)) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (T := CategoryTheory.nerve S)
      (fun t ↦ A (W (t.obj 0))) (A U)
      fun t ↦ hAmono (hsub (t.obj 0))) := by
  refine hA (T := CategoryTheory.nerve S)
    (fun t ↦ W (t.obj 0)) (fun e ↦ (hord _ _).2 (leOfHom (e.map' 0 1))) U
    (fun t ↦ hsub _) (fun P hP hPU ↦ ?_) fun P ht ↦ ?_
  · obtain ⟨a, hPa⟩ := hfin P hP hPU
    exact ⟨nerveEquiv.symm a, hPa⟩
  · obtain ⟨t, ht⟩ := ht
    choose c hce using fun a ↦ hmeet a (t.obj 0)
    refine SSet.isWeakEquivalence_terminal_nerve_part (fun a ↦ P ⊆ (W a : Set M)) c (t.obj 0) ht
      (fun a hPa ↦ ⟨?_, ?_, ?_⟩) fun a b _ _ hab ↦ ?_
    · rw [hce a]
      exact subset_inter hPa ht
    · exact (hord _ _).1 ((hce a).trans_le inf_le_left)
    · exact (hord _ _).1 ((hce a).trans_le inf_le_right)
    · refine (hord _ _).1 ?_
      rw [hce a, hce b]
      exact inf_le_inf_right _ ((hord _ _).2 hab)

include hA hord in
/-- If `Bx` is a basis for the finite subsets of an open subset `V₀` that is closed under
intersection, then an index containing every member of `Bx` inside an open `W' ≤ V₀` models, by
its members inside `W'`, the value of the family at `W'`. -/
theorem isWeakEquivalence_toUnion_part {W' V₀ : Opens M} (hW' : W' ≤ V₀)
    (Bx : Set (Opens M)) (hinf : ∀ p ∈ Bx, ∀ q ∈ Bx, p ⊓ q ∈ Bx)
    (hbasis : ∀ O : Opens M, O ≤ V₀ → ∀ P : Set M, P.Finite → P ⊆ O →
      ∃ b ∈ Bx, P ⊆ (b : Set M) ∧ b ≤ O)
    (hall : ∀ b ∈ Bx, b ≤ W' → ∃ a, W a = b)
    (hR : ∀ t : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}) _⦋0⦌, W (t.1.obj 0) ≤ W') :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (T := ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}))
      (fun t ↦ A (W (t.1.obj 0))) (A W')
      fun t ↦ hAmono (hR t)) := by
  let Sb := {a : S // W a ≤ W' ∧ W a ∈ Bx}
  let Wb : Sb → Opens M := fun a ↦ W a.1
  have hordb : ∀ a b : Sb, Wb a ≤ Wb b ↔ a ≤ b := fun a b ↦ hord a.1 b.1
  have hboxes : ∀ U : Opens M, U ≤ W' → ∀ P : Set M, P.Finite → P ⊆ U →
      ∃ a : Sb, Wb a ≤ U ∧ P ⊆ (Wb a : Set M) := fun U hU P hP hPU ↦ by
    obtain ⟨b, hb, hPb, hbU⟩ := hbasis U (hU.trans hW') P hP hPU
    obtain ⟨a, rfl⟩ := hall b hb (hbU.trans hU)
    exact ⟨⟨a, hbU.trans hU, hb⟩, hbU, hPb⟩
  have hmeet : ∀ a b : Sb, ∃ c : Sb, Wb c = Wb a ⊓ Wb b := by
    rintro ⟨a, ha, hp⟩ ⟨b, -, hq⟩
    obtain ⟨c, hc⟩ := hall _ (hinf _ hp _ hq) (inf_le_left.trans ha)
    exact ⟨⟨c, hc.trans_le (inf_le_left.trans ha), by rw [hc]; exact hinf _ hp _ hq⟩, hc⟩
  have hmonoS : ∀ e : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}) _⦋1⦌,
      W (e.1.obj 0) ≤ W (e.1.obj 1) := fun e ↦ (hord _ _).2 (leOfHom (e.1.map' 0 1))
  refine (SSet.mappingSimplex.isWeakEquivalence_toUnion_iff_of_related
    (fun t : (CategoryTheory.nerve Sb) _⦋0⦌ ↦ A (Wb (t.obj 0)))
    (fun t (t' : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}) _⦋0⦌) ↦ Wb (t.obj 0) ≤ W (t'.1.obj 0)) _
    (fun e ↦ hAmono (hmonoS e))
    (fun e _ h ↦ le_trans h (hmonoS e))
    (fun _ _ h ↦ hAmono h)
    _ (fun t ↦ hAmono (t.obj 0).2.1) _ (fun {n} t _ ↦ ?_)
    fun t' ↦ ?_).1
    (isWeakEquivalence_toUnion_nerve hA hordb hmeet W' (fun a ↦ a.2.1) fun P hP hPU ↦
      let ⟨a, _, ha⟩ := hboxes W' le_rfl P hP hPU; ⟨a, ha⟩)
  · have hlast : ∀ i, Wb (t.obj i) ≤ Wb (t.obj (Fin.last n)) := fun i ↦
      (hordb _ _).2 (leOfHom (t.map (CategoryTheory.homOfLE (Fin.le_last i))))
    exact SSet.isWeakEquivalence_terminal_nerve_part_part (fun a ↦ W a ≤ W')
      (fun a ↦ ∀ i, Wb (t.obj i) ≤ W a) (fun _ ↦ (t.obj (Fin.last n)).1)
      (t.obj (Fin.last n)).1 ⟨(t.obj (Fin.last n)).2.1, hlast⟩
      (fun a _ ha ↦ ⟨(t.obj (Fin.last n)).2.1, hlast, (hord _ _).1 (ha _), le_rfl⟩)
      fun _ _ _ _ _ _ _ ↦ le_rfl
  · exact isWeakEquivalence_toUnion_meets hA hordb hmeet
      (fun a ↦ Wb a ≤ W (t'.1.obj 0)) (fun a c ha hca ↦ le_trans ((hordb _ _).2 hca) ha) _
      (fun t ↦ t.2 0) fun P hP hPU ↦ hboxes _ (hR t') P hP hPU

include hA hord in
/-- **Disks in a cover.** The disks lying in the members of a family of open subsets that
contains each finite subset in a member model the whole of a family that is modelled by
covers. -/
theorem isWeakEquivalence_snd_disks (hAtop : A ⊤ = ⊤) (𝒟 𝒰 : Set (Opens M))
    (hbox : ∀ V₀ ∈ 𝒟, ∃ Bx ⊆ 𝒟, (∀ p ∈ Bx, ∀ q ∈ Bx, p ⊓ q ∈ Bx) ∧
      ∀ O : Opens M, O ≤ V₀ → ∀ P : Set M, P.Finite → P ⊆ O →
        ∃ b ∈ Bx, P ⊆ (b : Set M) ∧ b ≤ O)
    (hnhds : ∀ U ∈ 𝒰, ∀ P : Set M, P.Finite → P ⊆ U →
      ∃ V ∈ 𝒟, P ⊆ (V : Set M) ∧ V ≤ U)
    (hdisk : ∀ a, ∃ V₀ ∈ 𝒟, W a ≤ V₀) (hsub : ∀ a, ∃ U ∈ 𝒰, W a ≤ U)
    (hall : ∀ V ∈ 𝒟, (∃ U ∈ 𝒰, V ≤ U) → ∃ a, W a = V)
    (hcov : ∀ P : Set M, P.Finite → ∃ U ∈ 𝒰, P ⊆ (U : Set M)) :
    Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t : (CategoryTheory.nerve S) _⦋0⦌ ↦ A (W (t.obj 0))).ι ≫
        snd (CategoryTheory.nerve S) K) := by
  let B : Set (Opens M) := {V | (∃ U ∈ 𝒰, V ≤ U) ∧ ∃ V₀ ∈ 𝒟, V ≤ V₀}
  have hB : ∀ V ∈ B, ∀ V' ∈ B, V ⊓ V' ∈ B := by
    rintro V ⟨⟨U, hU, hVU⟩, V₀, hV₀, hV⟩ V' -
    exact ⟨⟨U, hU, inf_le_left.trans hVU⟩, V₀, hV₀, inf_le_left.trans hV⟩
  let V : (CategoryTheory.nerve (ULift.{u + 1} B)) _⦋0⦌ → Opens M := fun t ↦ (t.obj 0).down.1
  have key : ∀ (L : K.Subcomplex) (h : A ⊤ = L), Canon.IsWeakEquivalence
      (SSet.mappingSimplex.toUnion (fun t ↦ A (V t)) L
        fun t ↦ (hAmono le_top).trans_eq h) := by
    rintro _ rfl
    refine hA V (fun e ↦ memberAt_mono B e) ⊤ (fun _ ↦ le_top) (fun P hP _ ↦ ?_) fun P hP ↦ ?_
    · obtain ⟨U, hU, hPU⟩ := hcov P hP
      obtain ⟨Q, hQ, hPQ, hQU⟩ := hnhds U hU P hP hPU
      exact ⟨nerveEquiv.symm (ULift.up ⟨Q, ⟨⟨U, hU, hQU⟩, Q, hQ, le_rfl⟩⟩), hPQ⟩
    · obtain ⟨t, ht⟩ := hP
      exact isWeakEquivalence_terminal_membersContaining hB ⟨_, (t.obj 0).down.2, ht⟩
  have : IsIso (⊤ : K.Subcomplex).ι := ⟨SSet.Subcomplex.lift (𝟙 _) le_top, rfl, rfl⟩
  refine (((SSet.mappingSimplex.isWeakEquivalence_toUnion_iff_of_related
    (fun t : (CategoryTheory.nerve S) _⦋0⦌ ↦ A (W (t.obj 0)))
    (fun t t' ↦ W (t.obj 0) ≤ V t') (fun t' ↦ A (V t'))
    (fun e ↦ hAmono (memberAt_mono B e)) (fun e _ h ↦ le_trans h (memberAt_mono B e))
    (fun _ _ h ↦ hAmono h) ⊤ (fun _ ↦ le_top) (fun _ ↦ le_top) (fun {m} t _ ↦ ?_)
    fun t' ↦ ?_).2 (key ⊤ hAtop)).comp (Canon.IsWeakEquivalence.of_isIso (⊤ : K.Subcomplex).ι) :)
  · have h := isWeakEquivalence_terminal_membersContaining hB
      (P := ⋃ i, (W (t.obj i) : Set M)) ⟨W (t.obj (Fin.last m)),
        ⟨hsub _, hdisk _⟩, iUnion_subset fun i ↦
          (hord _ _).2 (leOfHom (t.map (CategoryTheory.homOfLE (Fin.le_last i))))⟩
    rw [funext fun t' : (CategoryTheory.nerve (ULift.{u + 1} B)) _⦋0⦌ ↦
      propext (iUnion_subset_iff (s := fun i ↦ (W (t.obj i) : Set M)) (t := memberAt B t'))] at h
    exact h
  · obtain ⟨⟨U, hU, hVU⟩, V₀, hV₀, hV⟩ := (t'.obj 0).down.2
    obtain ⟨Bx, hBx, hinf, hbasis⟩ := hbox V₀ hV₀
    exact isWeakEquivalence_toUnion_part hA hord hV Bx hinf hbasis
      (fun b hb hbV ↦ hall b (hBx hb) ⟨U, hU, hbV.trans hVU⟩) fun t ↦ by simpa using t.2 0

include hA hord in
/-- In a Hausdorff space with charts in `ℝ^n`, the open subsets homeomorphic to disjoint unions
of copies of `ℝ^n` in the members of a family that contains each finite subset in a member model
the whole of a family that is modelled by covers. -/
theorem isWeakEquivalence_snd_diskUnions [T2Space M] (hAtop : A ⊤ = ⊤) {n : ℕ}
    (hchart : ∀ x : M, ∃ g : EuclideanSpace ℝ (Fin n) → M,
      Topology.IsOpenEmbedding g ∧ x ∈ range g)
    (𝒰 : Set (Opens M))
    (hdisk : ∀ a, ∃ k : ℕ, Nonempty (W a ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)))
    (hsub : ∀ a, ∃ U ∈ 𝒰, W a ≤ U)
    (hall : ∀ V : Opens M, (∃ k : ℕ, Nonempty (V ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))) →
      (∃ U ∈ 𝒰, V ≤ U) → ∃ a, W a = V)
    (hcov : ∀ P : Set M, P.Finite → ∃ U ∈ 𝒰, P ⊆ (U : Set M)) :
    Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t : (CategoryTheory.nerve S) _⦋0⦌ ↦ A (W (t.obj 0))).ι ≫
        snd (CategoryTheory.nerve S) K) := by
  refine isWeakEquivalence_snd_disks hA hord hAtop
    {V | ∃ k : ℕ, Nonempty (V ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))} 𝒰 ?_
    (fun U _ P hP hPU ↦ ?_) (fun a ↦ ⟨W a, hdisk a, le_rfl⟩) hsub hall hcov
  · rintro V₀ ⟨k, ⟨e₀⟩⟩
    obtain ⟨B, hinf, hdisks, hbasis⟩ := exists_box_family e₀
    have hval : Topology.IsOpenEmbedding (Subtype.val : V₀ → M) :=
      V₀.2.isOpenEmbedding_subtypeVal
    let toM : Opens V₀ → Opens M := fun b ↦ ⟨Subtype.val '' (b : Set V₀), hval.isOpenMap _ b.2⟩
    refine ⟨toM '' B, ?_, ?_, fun O hO P hP hPO ↦ ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨l, ⟨h⟩⟩ := hdisks b hb
      exact ⟨l, ⟨(hval.isEmbedding.homeomorphImage _).symm.trans h⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p ⊓ q, hinf p hp q hq, Opens.ext (image_inter Subtype.val_injective)⟩
    · obtain ⟨b, hb, hPb, hbO⟩ := hbasis _ (O.2.preimage continuous_subtype_val)
        (Subtype.val ⁻¹' P) (hP.preimage Subtype.val_injective.injOn) (preimage_mono hPO)
      exact ⟨toM b, ⟨b, hb, rfl⟩, fun x hx ↦ ⟨⟨x, hO (hPO hx)⟩, hPb hx, rfl⟩,
        image_subset_iff.2 hbO⟩
  · obtain ⟨V, k, hV, hPV, hVU⟩ :=
      exists_disk_union_of_finite U.2 hP hPU fun x _ ↦ hchart x
    exact ⟨V, ⟨k, hV⟩, hPV, hVU⟩

end Generic

/-- In a Hausdorff space with charts in `ℝ^n`, the open subsets homeomorphic to disjoint unions
of copies of `ℝ^n` in the members of a family that contains each finite subset in a member model
the embeddings of a disjoint union of copies of `ℝ^n`. -/
theorem isWeakEquivalence_snd_rangeUp_diskUnions {S : Type (u + 1)} [Preorder S]
    {W : S → Opens M} (hord : ∀ a b, W a ≤ W b ↔ a ≤ b) [T2Space M] {n m : ℕ}
    (hchart : ∀ x : M, ∃ g : EuclideanSpace ℝ (Fin n) → M,
      Topology.IsOpenEmbedding g ∧ x ∈ range g)
    (e : D ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) (𝒰 : Set (Opens M))
    (hdisk : ∀ a, ∃ k : ℕ, Nonempty (W a ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)))
    (hsub : ∀ a, ∃ U ∈ 𝒰, W a ≤ U)
    (hall : ∀ V : Opens M, (∃ k : ℕ, Nonempty (V ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))) →
      (∃ U ∈ 𝒰, V ≤ U) → ∃ a, W a = V)
    (hcov : ∀ P : Set M, P.Finite → ∃ U ∈ 𝒰, P ⊆ (U : Set M)) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t : (CategoryTheory.nerve S) _⦋0⦌ ↦
      TopCat.singPart (embTop D M) (rangeUp D (W (t.obj 0) : Set M))).ι ≫
        snd (CategoryTheory.nerve S) (TopCat.toSSet.obj (embTop D M))) := by
  have : LocallyCompactSpace D := e.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C, hCf, hC⟩ := exists_shrinking e
  have htop : TopCat.singPart (embTop D M) (rangeUp D ((⊤ : Opens M) : Set M)) = ⊤ :=
    top_unique fun _ _ _ _ ↦ subset_univ _
  refine (isWeakEquivalence_snd_diskUnions (S := S) (W := W)
    (K := TopCat.toSSet.obj (embTop D M))
    (A := fun V ↦ TopCat.singPart (embTop D M) (rangeUp D (V : Set M)))
    (hAmono := fun {V V'} h ↦ TopCat.singPart_mono (rangeUp_mono (SetLike.coe_subset_coe.2 h)))
    ?_ hord htop hchart 𝒰 hdisk hsub hall hcov :)
  intro T V h U hU hfin hP
  exact isWeakEquivalence_toUnion_rangeUp_cover hCf hC (T := T) V h U hU hfin hP

end HomologyTheories

end
