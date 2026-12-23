import Canon.Bridge.Proofs.FactorizationHomology.Finality.EmbeddingCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.IndexExchange

/-!
# Disjoint unions of discs in the members of a cover

The disjoint unions of planes in a surface are not closed under intersection.  Exchanging the
index twice, with the open subsets inside embedded disjoint unions of planes and with unions of
boxes in one of these, shows that those in the members of a family of open subsets containing each
finite set of points in planes in a member model the spaces of embeddings.

## Main results

* `FactorizationHomology.Surface.isWeakEquivalence_toUnion_rangeUp`
* `FactorizationHomology.Surface.isWeakEquivalence_snd_rangeUp_discs`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Limits TopologicalSpace
open CartesianMonoidalCategory (fst snd)

universe u w

noncomputable section

namespace SSet

variable {S : Type w} [Preorder S] (Q R : S → Prop)

/-- A part of a part of the nerve of a preorder with a monotone choice below each member and
below a fixed one is weakly contractible. -/
theorem isWeakEquivalence_terminal_nerve_part_part (G : S → S) (d : S) (hd₀ : Q d ∧ R d)
    (hG : ∀ a, Q a → R a → Q (G a) ∧ R (G a) ∧ G a ≤ a ∧ G a ≤ d)
    (hmono : ∀ a b, Q a → R a → Q b → R b → a ≤ b → G a ≤ G b) :
    Canon.IsWeakEquivalence (terminal.from
      (((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ Q (t.obj 0) :
        SSet.{w}).fullSubcomplex_o fun t ↦ R (t.1.obj 0) : SSet.{w})) := by
  let A : Set S := {a | Q a ∧ R a}
  have h : Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve A)) :=
    isWeakEquivalence_terminalFrom_nerve_of_choice
      (fun a ↦ ⟨G a.1, (hG _ a.2.1 a.2.2).1, (hG _ a.2.1 a.2.2).2.1⟩) ⟨d, hd₀⟩
      (fun a ↦ ⟨CategoryTheory.homOfLE (hG _ a.2.1 a.2.2).2.2.1⟩)
      (fun a ↦ ⟨CategoryTheory.homOfLE (hG _ a.2.1 a.2.2).2.2.2⟩)
      fun {a b} f ↦ ⟨CategoryTheory.homOfLE (hmono _ _ a.2.1 a.2.2 b.2.1 b.2.2 (leOfHom f))⟩
  let e : CategoryTheory.nerve A ≅
      (((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ Q (t.obj 0) :
        SSet.{w}).fullSubcomplex_o fun t ↦ R (t.1.obj 0) : SSet.{w}) :=
    { hom :=
        { app := fun m ↦ ↾fun x ↦
            ⟨⟨(nerveMap (Subtype.mono_coe (· ∈ A)).functor).app m x, fun i ↦ (x.obj i).2.1⟩,
              fun i ↦ (x.obj i).2.2⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ ↾fun x ↦
            Monotone.functor (f := fun i ↦ (⟨x.1.1.obj i, x.1.2 i, x.2 i⟩ : A))
              fun _ _ hij ↦ leOfHom (x.1.1.map (CategoryTheory.homOfLE hij))
          naturality := fun _ _ _ ↦ rfl } }
  have : IsIso e.inv := e.isIso_inv
  have := (Canon.IsWeakEquivalence.of_isIso e.inv).comp h
  rwa [terminal.comp_from] at this

omit Q in
/-- A part of the nerve of a preorder with a monotone choice below each member and below a fixed
one is weakly contractible. -/
theorem isWeakEquivalence_terminal_nerve_part (G : S → S) (d : S) (hd₀ : R d)
    (hG : ∀ a, R a → R (G a) ∧ G a ≤ a ∧ G a ≤ d)
    (hmono : ∀ a b, R a → R b → a ≤ b → G a ≤ G b) :
    Canon.IsWeakEquivalence (terminal.from
      ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ R (t.obj 0) : SSet.{w})) := by
  let A : Set S := {a | R a}
  have h : Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve A)) :=
    isWeakEquivalence_terminalFrom_nerve_of_choice (fun a ↦ ⟨G a.1, (hG _ a.2).1⟩) ⟨d, hd₀⟩
      (fun a ↦ ⟨CategoryTheory.homOfLE (hG _ a.2).2.1⟩)
      (fun a ↦ ⟨CategoryTheory.homOfLE (hG _ a.2).2.2⟩)
      fun {a b} f ↦ ⟨CategoryTheory.homOfLE (hmono _ _ a.2 b.2 (leOfHom f))⟩
  let e : CategoryTheory.nerve A ≅
      ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ R (t.obj 0) : SSet.{w}) :=
    { hom :=
        { app := fun m ↦ ↾fun x ↦
            ⟨(nerveMap (Subtype.mono_coe (· ∈ A)).functor).app m x, fun i ↦ (x.obj i).2⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ ↾fun x ↦
            Monotone.functor (f := fun i ↦ (⟨x.1.obj i, x.2 i⟩ : A))
              fun _ _ hij ↦ leOfHom (x.1.map (CategoryTheory.homOfLE hij))
          naturality := fun _ _ _ ↦ rfl } }
  have : IsIso e.inv := e.isIso_inv
  have := (Canon.IsWeakEquivalence.of_isIso e.inv).comp h
  rwa [terminal.comp_from] at this

end SSet

namespace TopCat

variable (X : TopCat.{w})

/-- Open subsets of a subset with weakly contractible parts of the index on the members
containing a compact set model the singular simplices of the subset they cover. -/
theorem isWeakEquivalence_toUnion_singPart_cover {T : SSet.{w}} (O : T _⦋0⦌ → Set X) (A : Set X)
    (hsub : ∀ t, O t ⊆ A) (hO : ∀ t, IsOpen (O t)) (hcover : ∀ x ∈ A, ∃ t, x ∈ O t)
    (hcontr : ∀ K : Set X, IsCompact K → (∃ t, K ⊆ O t) →
      Canon.IsWeakEquivalence
        (terminal.from (T.fullSubcomplex_o fun t ↦ K ⊆ O t : SSet.{w}))) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (fun t ↦ singPart X (O t)) (singPart X A)
      fun t ↦ singPart_mono (hsub t)) := by
  refine SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover
    (fun {a b} v σ ↦ (toSSetObjEquiv X (op ⦋a⦌)).symm ((toSSetObjEquiv X (op ⦋b⦌) σ).comp v))
    (fun _ _ ↦ rfl)
    (fun v w σ ↦ by
      simp only [Equiv.apply_symm_apply]
      rfl)
    (fun t ↦ singPart X (O t)) (singPart X A) _
    (fun v σ hσ p ↦ by
      rw [Equiv.apply_symm_apply]
      exact hσ (v p))
    (fun t _ _ v σ hσ p ↦ by
      rw [Equiv.apply_symm_apply]
      exact hσ (v p))
    (fun {m} σ hσ x ↦ ?_) fun {m} σ t hσ ↦ ?_
  · obtain ⟨t, ht⟩ := hcover _ (hσ x)
    exact ⟨t, toSSetObjEquiv X (op ⦋m⦌) σ ⁻¹' O t,
      (hO t).preimage (toSSetObjEquiv X (op ⦋m⦌) σ).continuous, ht, fun v hv p ↦ by
        rw [Equiv.apply_symm_apply]
        exact hv ⟨p, rfl⟩⟩
  · convert hcontr (range (toSSetObjEquiv X (op ⦋m⦌) σ))
      (isCompact_range (toSSetObjEquiv X (op ⦋m⦌) σ).continuous) ⟨t, range_subset_iff.2 hσ⟩
      using 5
    exact range_subset_iff.symm

end TopCat

namespace FactorizationHomology.Surface

variable {s : Bool} {D M : Surface.{u} s}

/-- Embeddings with image in the members model those with image in an open subset they cover in
finite sets of points in planes. -/
theorem isWeakEquivalence_toUnion_rangeUp (hD : D.IsDiskUnion false) {T : SSet.{u + 1}}
    (W : T _⦋0⦌ → Opens M) (hmono : ∀ e : T _⦋1⦌, W (T.δ 1 e) ≤ W (T.δ 0 e)) (U : Opens M)
    (hsub : ∀ t, W t ≤ U)
    (hfin : ∀ P : Set M, P.Finite → P ⊆ U →
      (∀ x ∈ P, ∃ f : plane.{u} s ⟶ M, x ∈ range (Hom.toContinuousMap f)) →
        ∃ t, P ⊆ (W t : Set M))
    (hcontr : ∀ P : Set M, (∃ t, P ⊆ (W t : Set M)) → Canon.IsWeakEquivalence
      (terminal.from (T.fullSubcomplex_o fun t ↦ P ⊆ (W t : Set M) : SSet.{u + 1}))) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (fun t ↦ TopCat.singPart (homTop D M) (rangeUp D (W t : Set M)))
      (TopCat.singPart (homTop D M) (rangeUp D (U : Set M)))
      fun t ↦ TopCat.singPart_mono (rangeUp_mono (hsub t))) := by
  obtain ⟨C, hCf, hC⟩ := hD.exists_shrinking
  let A := fun V : Set M ↦ TopCat.singPart (homTop D M) (homsMapping D C V)
  let B := fun V : Set M ↦ TopCat.singPart (homTop D M) (rangeUp D V)
  have hAB : ∀ V : Set M, B V ≤ A V := fun V ↦
    TopCat.singPart_mono (rangeUp_subset_homsMapping C V)
  have hle : ∀ t, B (W t) ≤ (A (W t)).preimage (𝟙 _) := fun t ↦ hAB _
  have hmap := SSet.mappingSimplex.isWeakEquivalence_map hle
    (fun e ↦ TopCat.singPart_mono (rangeUp_mono (hmono e)))
    (fun e ↦ TopCat.singPart_mono (homsMapping_mono (hmono e)))
    fun t ↦ isWeakEquivalence_singPart_rangeUp hC (W t).2
  refine ((isWeakEquivalence_singPart_rangeUp hC U.2).comp_iff_left).1 ?_
  rw [show SSet.mappingSimplex.toUnion (fun t ↦ B (W t)) (B U)
      (fun t ↦ TopCat.singPart_mono (rangeUp_mono (hsub t))) ≫ Subfunctor.homOfLe (hAB U) =
      SSet.mappingSimplex.map hle ≫ SSet.mappingSimplex.toUnion (fun t ↦ A (W t)) (A U)
        (fun t ↦ TopCat.singPart_mono (homsMapping_mono (hsub t))) from rfl]
  refine hmap.comp (TopCat.isWeakEquivalence_toUnion_singPart_cover _ _ _
    (fun t ↦ homsMapping_mono (hsub t)) (fun t ↦ isOpen_homsMapping hCf (W t).2)
    (fun e he ↦ ?_) fun K _ hK ↦ ?_)
  · obtain ⟨t, ht⟩ := hfin _ (hCf.image (Hom.toContinuousMap e.down))
      (image_subset_iff.2 he) fun y hy ↦ by
      obtain ⟨z, -, rfl⟩ := hy
      exact exists_plane_apply_mem_range hD e.down z
    exact ⟨t, fun z hz ↦ ht ⟨z, hz, rfl⟩⟩
  · let P : Set M := ⋃ e ∈ K, Hom.toContinuousMap e.down '' C
    have hiff : ∀ V : Set M, P ⊆ V ↔ K ⊆ homsMapping D C V := fun V ↦
      ⟨fun h e he x hx ↦ h (mem_biUnion he ⟨x, hx, rfl⟩),
        fun h ↦ iUnion₂_subset fun e he ↦ image_subset_iff.2 (h he)⟩
    obtain ⟨t, ht⟩ := hK
    have h := hcontr P ⟨t, (hiff _).2 ht⟩
    rw [funext fun t : T _⦋0⦌ ↦ propext (hiff (W t : Set M))] at h
    exact h

variable {S : Type (u + 1)} [Preorder S] {W : S → Opens M} (hord : ∀ a b, W a ≤ W b ↔ a ≤ b)

include hord in
/-- Members closed under intersection that contain each finite set of points of an open subset
model the embeddings with image in it, also as a part of a larger index. -/
theorem isWeakEquivalence_toUnion_rangeUp_meets (hD : D.IsDiskUnion false)
    (hmeet : ∀ a b, ∃ c, W c = W a ⊓ W b) (Q : S → Prop) (hQinf : ∀ a c, Q a → c ≤ a → Q c)
    (U : Opens M) (hsub : ∀ t : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ Q (t.obj 0) : SSet.{u + 1}) _⦋0⦌, W (t.1.obj 0) ≤ U)
    (hfin : ∀ P : Set M, P.Finite → P ⊆ U → ∃ a, Q a ∧ P ⊆ (W a : Set M)) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (T := ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ Q (t.obj 0) : SSet.{u + 1}))
      (fun t ↦ TopCat.singPart (homTop D M) (rangeUp D (W (t.1.obj 0) : Set M)))
      (TopCat.singPart (homTop D M) (rangeUp D (U : Set M)))
      fun t ↦ TopCat.singPart_mono (rangeUp_mono (hsub t))) := by
  refine isWeakEquivalence_toUnion_rangeUp hD
    (T := ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ Q (t.obj 0) : SSet.{u + 1}))
    (fun t ↦ W (t.1.obj 0)) (fun e ↦ (hord _ _).2 (leOfHom (e.1.map' 0 1))) U hsub
    (fun P hP hPU _ ↦ ?_)
    fun P ht ↦ ?_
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

include hord in
/-- Members closed under intersection that contain each finite set of points of an open subset
model the embeddings with image in it. -/
theorem isWeakEquivalence_toUnion_rangeUp_nerve (hD : D.IsDiskUnion false)
    (hmeet : ∀ a b, ∃ c, W c = W a ⊓ W b) (U : Opens M) (hsub : ∀ a, W a ≤ U)
    (hfin : ∀ P : Set M, P.Finite → P ⊆ U → ∃ a, P ⊆ (W a : Set M)) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (T := CategoryTheory.nerve S)
      (fun t ↦ TopCat.singPart (homTop D M) (rangeUp D (W (t.obj 0) : Set M)))
      (TopCat.singPart (homTop D M) (rangeUp D (U : Set M)))
      fun t ↦ TopCat.singPart_mono (rangeUp_mono (hsub (t.obj 0)))) := by
  refine isWeakEquivalence_toUnion_rangeUp hD (T := CategoryTheory.nerve S)
    (fun t ↦ W (t.obj 0)) (fun e ↦ (hord _ _).2 (leOfHom (e.map' 0 1))) U
    (fun t ↦ hsub _) (fun P hP hPU _ ↦ ?_)
    fun P ht ↦ ?_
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

include hord in
/-- The disjoint unions of planes inside an open subset of an embedded one model the embeddings
with image in it. -/
theorem isWeakEquivalence_toUnion_rangeUp_part (hD : D.IsDiskUnion false) (W' : Opens M)
    {D₀ : Surface.{u} s} (hD₀ : D₀.IsDiskUnion false) (g : D₀ ⟶ M)
    (hg : (W' : Set M) ⊆ range (Hom.toContinuousMap g))
    (hall : ∀ (D' : Surface.{u} s) (j : D' ⟶ M), D'.IsDiskUnion false →
      range (Hom.toContinuousMap j) ⊆ (W' : Set M) →
        ∃ a, (W a : Set M) = range (Hom.toContinuousMap j))
    (hR : ∀ t : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}) _⦋0⦌, W (t.1.obj 0) ≤ W') :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (T := ((CategoryTheory.nerve S).fullSubcomplex_o fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}))
      (fun t ↦ TopCat.singPart (homTop D M) (rangeUp D (W (t.1.obj 0) : Set M)))
      (TopCat.singPart (homTop D M) (rangeUp D (W' : Set M)))
      fun t ↦ TopCat.singPart_mono (rangeUp_mono (hR t))) := by
  obtain ⟨Bx, hBinf, hBdisk, hBbasis⟩ := hD₀.exists_box_family
  have hginj := Hom.injective g
  let Sb := {a : S // W a ≤ W' ∧
    ∃ b ∈ Bx, (W a : Set M) = Hom.toContinuousMap g '' (b : Set D₀)}
  let Wb : Sb → Opens M := fun a ↦ W a.1
  have hordb : ∀ a b : Sb, Wb a ≤ Wb b ↔ a ≤ b := fun a b ↦ hord a.1 b.1
  have hbox : ∀ b ∈ Bx, Hom.toContinuousMap g '' (b : Set D₀) ⊆ W' →
      ∃ a : Sb, (Wb a : Set M) = Hom.toContinuousMap g '' (b : Set D₀) := fun b hb hbW ↦ by
    obtain ⟨D', j, hD', hj⟩ := hBdisk b hb
    have hr : range (Hom.toContinuousMap (j ≫ g)) = Hom.toContinuousMap g '' (b : Set D₀) := by
      rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp, hj]
    obtain ⟨a, ha⟩ := hall D' (j ≫ g) hD' (hr ▸ hbW)
    exact ⟨⟨a, SetLike.coe_subset_coe.1 ((ha.trans hr).trans_subset hbW), b, hb, ha.trans hr⟩,
      ha.trans hr⟩
  have hboxes : ∀ (U : Opens M), U ≤ W' → ∀ P : Set M, P.Finite → P ⊆ U →
      ∃ a : Sb, Wb a ≤ U ∧ P ⊆ (Wb a : Set M) := fun U hU P hP hPU ↦ by
    obtain ⟨b, hb, hPb, hbU⟩ := hBbasis (Hom.toContinuousMap g ⁻¹' U)
      (U.2.preimage (Hom.toContinuousMap g).continuous) (Hom.toContinuousMap g ⁻¹' P)
      (hP.preimage hginj.injOn) (preimage_mono hPU)
    have hbU' : Hom.toContinuousMap g '' (b : Set D₀) ⊆ U := image_subset_iff.2 hbU
    obtain ⟨a, he⟩ := hbox b hb (hbU'.trans hU)
    refine ⟨a, SetLike.coe_subset_coe.1 (he.trans_subset hbU'), fun x hx ↦ he.symm ▸ ?_⟩
    obtain ⟨y, rfl⟩ := hg (hU (hPU hx))
    exact ⟨y, hPb hx, rfl⟩
  have hmeet : ∀ a b : Sb, ∃ c : Sb, Wb c = Wb a ⊓ Wb b := by
    rintro ⟨a, ha, p, hp, hpa⟩ ⟨b, -, q, hq, hqb⟩
    have e : Hom.toContinuousMap g '' ((p ⊓ q : Opens D₀) : Set D₀) =
        ((W a ⊓ W b : Opens M) : Set M) := by
      rw [Opens.coe_inf, Opens.coe_inf, image_inter hginj, hpa, hqb]
    obtain ⟨c, hce⟩ := hbox (p ⊓ q) (hBinf p hp q hq) (e.trans_subset fun x hx ↦ ha hx.1)
    exact ⟨c, SetLike.coe_injective (hce.trans e)⟩
  have hmonoS : ∀ e : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}) _⦋1⦌,
      W (e.1.obj 0) ≤ W (e.1.obj 1) := fun e ↦ (hord _ _).2 (leOfHom (e.1.map' 0 1))
  refine (SSet.mappingSimplex.isWeakEquivalence_toUnion_iff_of_related
    (fun t : (CategoryTheory.nerve Sb) _⦋0⦌ ↦
      TopCat.singPart (homTop D M) (rangeUp D (Wb (t.obj 0) : Set M)))
    (fun t (t' : ((CategoryTheory.nerve S).fullSubcomplex_o
      fun t ↦ W (t.obj 0) ≤ W' : SSet.{u + 1}) _⦋0⦌) ↦ Wb (t.obj 0) ≤ W (t'.1.obj 0)) _
    (fun e ↦ TopCat.singPart_mono (rangeUp_mono (hmonoS e)))
    (fun e _ h ↦ le_trans h (hmonoS e))
    (fun _ _ h ↦ TopCat.singPart_mono (rangeUp_mono h))
    _ (fun t ↦ TopCat.singPart_mono (rangeUp_mono (t.obj 0).2.1)) _ (fun {n} t _ ↦ ?_)
    fun t' ↦ ?_).1
    (isWeakEquivalence_toUnion_rangeUp_nerve hordb hD hmeet W' (fun a ↦ a.2.1) fun P hP hPU ↦
      let ⟨a, _, ha⟩ := hboxes W' le_rfl P hP hPU; ⟨a, ha⟩)
  · have hlast : ∀ i, Wb (t.obj i) ≤ Wb (t.obj (Fin.last n)) := fun i ↦
      (hordb _ _).2 (leOfHom (t.map (CategoryTheory.homOfLE (Fin.le_last i))))
    exact SSet.isWeakEquivalence_terminal_nerve_part_part (fun a ↦ W a ≤ W')
      (fun a ↦ ∀ i, Wb (t.obj i) ≤ W a) (fun _ ↦ (t.obj (Fin.last n)).1)
      (t.obj (Fin.last n)).1 ⟨(t.obj (Fin.last n)).2.1, hlast⟩
      (fun a _ ha ↦ ⟨(t.obj (Fin.last n)).2.1, hlast, (hord _ _).1 (ha _), le_rfl⟩)
      fun _ _ _ _ _ _ _ ↦ le_rfl
  · exact isWeakEquivalence_toUnion_rangeUp_meets hordb hD hmeet
      (fun a ↦ Wb a ≤ W (t'.1.obj 0)) (fun a c ha hca ↦ le_trans ((hordb _ _).2 hca) ha) _
      (fun t ↦ t.2 0) fun P hP hPU ↦ hboxes _ (hR t') P hP hPU

include hord in
/-- **Discs in a cover.** The disjoint unions of planes lying in the members of a family of open
subsets that contains each finite set of points in planes in a member model the spaces of
embeddings. -/
theorem isWeakEquivalence_snd_rangeUp_discs (hD : D.IsDiskUnion false) (𝒰 : Set (Opens M))
    (hdisc : ∀ a, ∃ (D₀ : Surface.{u} s) (g : D₀ ⟶ M),
      D₀.IsDiskUnion false ∧ (W a : Set M) ⊆ range (Hom.toContinuousMap g))
    (hsub : ∀ a, ∃ U ∈ 𝒰, W a ≤ U)
    (hall : ∀ (D' : Surface.{u} s) (j : D' ⟶ M), D'.IsDiskUnion false →
      (∃ U ∈ 𝒰, range (Hom.toContinuousMap j) ⊆ (U : Set M)) →
        ∃ a, (W a : Set M) = range (Hom.toContinuousMap j))
    (hcov : ∀ P : Set M, P.Finite →
      (∀ x ∈ P, ∃ f : plane.{u} s ⟶ M, x ∈ range (Hom.toContinuousMap f)) →
        ∃ U ∈ 𝒰, P ⊆ (U : Set M)) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t : (CategoryTheory.nerve S) _⦋0⦌ ↦
      TopCat.singPart (homTop D M) (rangeUp D (W (t.obj 0) : Set M))).ι ≫
        snd (CategoryTheory.nerve S) (TopCat.toSSet.obj (homTop D M))) := by
  let B : Set (Opens M) := {V | (∃ U ∈ 𝒰, V ≤ U) ∧ ∃ (D₀ : Surface.{u} s) (g : D₀ ⟶ M),
    D₀.IsDiskUnion false ∧ (V : Set M) ⊆ range (Hom.toContinuousMap g)}
  have hB : ∀ V ∈ B, ∀ V' ∈ B, V ⊓ V' ∈ B := by
    rintro V ⟨⟨U, hU, hVU⟩, D₀, g, hD₀, hg⟩ V' -
    exact ⟨⟨U, hU, inf_le_left.trans hVU⟩, D₀, g, hD₀, fun x hx ↦ hg hx.1⟩
  have hBfin : ∀ P : Set M, P.Finite →
      (∀ x ∈ P, ∃ f : plane.{u} s ⟶ M, x ∈ range (Hom.toContinuousMap f)) →
        ∃ V ∈ B, P ⊆ (V : Set M) := fun P hP hplane ↦ by
    obtain ⟨U, hU, hPU⟩ := hcov P hP hplane
    obtain ⟨D₀, g, hD₀, hPg, hgU⟩ := exists_isDiskUnion_of_finite U.2 hP hPU hplane
    exact ⟨⟨_, (Hom.isOpenEmbedding g).isOpen_range⟩, ⟨⟨U, hU, hgU⟩, D₀, g, hD₀, subset_rfl⟩, hPg⟩
  have hWB : ∀ a, W a ∈ B := fun a ↦ ⟨hsub a, hdisc a⟩
  have htop := isWeakEquivalence_snd_rangeUp (B := B) hB hBfin hD
  have : IsIso (⊤ : (TopCat.toSSet.obj (homTop D M)).Subcomplex).ι :=
    ⟨SSet.Subcomplex.lift (𝟙 _) le_top, rfl, rfl⟩
  refine ((Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso
      (⊤ : (TopCat.toSSet.obj (homTop D M)).Subcomplex).ι)).2
    ((SSet.mappingSimplex.isWeakEquivalence_toUnion_iff_of_related
      (fun t : (CategoryTheory.nerve S) _⦋0⦌ ↦
        TopCat.singPart (homTop D M) (rangeUp D (W (t.obj 0) : Set M)))
      (fun t t' ↦ W (t.obj 0) ≤ (t'.obj 0).down.1)
      (fun t' ↦ TopCat.singPart (homTop D M) (rangeUp D (memberAt B t')))
      (singPart_rangeUp_mono B D) (fun e t h ↦ le_trans h (memberAt_mono B e))
      (fun _ _ h ↦ TopCat.singPart_mono (rangeUp_mono h))
      ⊤ (fun _ ↦ le_top) (fun _ ↦ le_top) (fun {n} t _ ↦ ?_) fun t' ↦ ?_).2
      ((Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
        (⊤ : (TopCat.toSSet.obj (homTop D M)).Subcomplex).ι)).1 htop)) :)
  · have h := isWeakEquivalence_terminal_membersContaining hB
      (P := ⋃ i, (W (t.obj i) : Set M)) ⟨W (t.obj (Fin.last n)), hWB _, iUnion_subset fun i ↦
        (hord _ _).2 (leOfHom (t.map (CategoryTheory.homOfLE (Fin.le_last i))))⟩
    rw [funext fun t' : (CategoryTheory.nerve (ULift.{u + 1} B)) _⦋0⦌ ↦
      propext (iUnion_subset_iff (s := fun i ↦ (W (t.obj i) : Set M)) (t := memberAt B t'))] at h
    exact h
  · obtain ⟨⟨U, hU, hVU⟩, D₀, g, hD₀, hg⟩ := (t'.obj 0).down.2
    exact isWeakEquivalence_toUnion_rangeUp_part hord hD (t'.obj 0).down.1 hD₀ g hg
      (fun D' j hD' hj ↦ hall D' j hD' ⟨U, hU, hj.trans hVU⟩) fun t ↦ by simpa using t.2 0

end FactorizationHomology.Surface

end
