/-
Embeddings of stratified spaces with the same image, and homeomorphisms that are carried along them.
-/
import Canon.Lemmas.DefectTQFT.Bord.StratifiedEmbedding

/-!
# Images of embeddings that keep strata

Two embeddings that keep the strata and have the same image differ by a homeomorphism that keeps
them.  A homeomorphism with compact support is carried along an open embedding, with the identity
outside the image.

## Main definition

* `DefectTQFT.Coordinates.comap`: the coordinates of a subspace.

## Main results

* `Coordinates.exists_homeomorph_of_range_eq`: embeddings with the same image.
* `Coordinates.exists_spread`: homeomorphisms with compact support.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.Coordinates

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {X Y Z : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {D : Coordinates L c X} {E : Coordinates L c Y}
  {F : Coordinates L c Z}

/-- The coordinates of a subspace. -/
def comap (F : Coordinates L c Z) {f : X → Z} (hf : IsEmbedding f) : Coordinates L c X where
  val := F.val ∘ f
  isEmbedding := F.isEmbedding.comp hf
  nonneg x := F.nonneg (f x)
  vertices := F.vertices
  val_eq_zero x := F.val_eq_zero (f x)
  weight := F.weight
  weight_val x := F.weight_val (f x)
  label := F.label ∘ f
  card_le x := F.card_le (x := f x)
  orient := F.orient

/-- A map to a subspace keeps the strata if it does so as a map to the whole space. -/
theorem keepsAt_comap {g : Y → Z} (hg : IsEmbedding g) {f : X → Y} {x : X}
    (h : D.KeepsAt F (g ∘ f) x) : D.KeepsAt (F.comap hg) f x :=
  ⟨h.continuousAt.mono fun _ => hg.isInducing.continuousAt_iff.2, h.isPL, h.label_eq, h.exists_pos⟩

/-- Embeddings with the same image differ by a map that keeps the strata. -/
theorem IsStratifiedEmbedding.keepsAt_of_comp_eq {f : X → Z} {g : Y → Z} {e : X → Y}
    (hg : E.IsStratifiedEmbedding F g) (hf : D.IsStratifiedEmbedding F f) (h : g ∘ e = f) (x : X) :
    D.KeepsAt E e x := by
  have h₁ : D.KeepsAt (F.comap hg.isEmbedding) e x := keepsAt_comap _ (h ▸ hf.keepsAt x)
  have h₂ : E.KeepsAt (F.comap hg.isEmbedding) id (e x) := keepsAt_comap _ (hg.keepsAt (e x))
  have h₃ : (F.comap hg.isEmbedding).KeepsAt E id (e x) :=
    h₂.symm .id (fun _ => rfl) (hg.isPL_symm (e x))
  exact h₃.comp h₁

/-- Two embeddings with the same image differ by a homeomorphism that keeps the strata. -/
theorem exists_homeomorph_of_range_eq {f : X → Z} {g : Y → Z} (hf : D.IsStratifiedEmbedding F f)
    (hg : E.IsStratifiedEmbedding F g) (h : range f = range g) :
    ∃ e : X ≃ₜ Y, (∀ x, g (e x) = f x) ∧ (∀ x, D.KeepsAt E e x) ∧ ∀ y, E.KeepsAt D e.symm y := by
  let e : X ≃ₜ Y := hf.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr h).trans hg.isEmbedding.toHomeomorph.symm)
  have he (x : X) : g (e x) = f x :=
    congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply ⟨f x, h ▸ mem_range_self x⟩)
  exact ⟨e, he, hg.keepsAt_of_comp_eq hf (funext he), hf.keepsAt_of_comp_eq hg (funext fun y => by
    rw [Function.comp_apply, ← he, e.apply_symm_apply])⟩

/-- A map that keeps the strata and is the identity outside a compact set is carried along an open
embedding. -/
theorem IsStratifiedEmbedding.keepsAt_extend [T2Space Y] {f : X → Y}
    (hk : D.IsStratifiedEmbedding E f) (hf : IsOpenMap f) {g : X → X} (hg : ∀ x, D.KeepsAt D g x)
    {Q : Set X} (hQ : IsCompact Q) (h : ∀ x ∉ Q, g x = x) (y : Y) :
    E.KeepsAt E (Function.extend f (f ∘ g) id) y := by
  have hi := hk.isEmbedding.injective
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    have : Nonempty X := ⟨x⟩
    have hl := Function.leftInverse_invFun hi
    have h₁ : E.KeepsAt D (Function.invFun f) (f x) :=
      (hk.keepsAt x).symm ⟨hk.isEmbedding, hf.isOpen_range⟩ hl (hk.isPL_symm x)
    have h₂ : E.KeepsAt E (f ∘ g ∘ Function.invFun f) (f x) :=
      KeepsAt.comp (hk.keepsAt _) (KeepsAt.comp (hg _) h₁)
    refine h₂.congr ?_
    filter_upwards [hf.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    obtain ⟨z, rfl⟩ := hz
    rw [hi.extend_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, hl]
  · have hid : E.KeepsAt E id y := keepsAt_of_val_eq (.of_forall fun _ => ⟨rfl, rfl⟩)
      fun _ _ _ _ _ _ => rfl
    refine hid.congr ?_
    filter_upwards [(hQ.image hk.isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩] with z hz
    by_cases hz' : ∃ x, f x = z
    · obtain ⟨x, rfl⟩ := hz'
      rw [hi.extend_apply, Function.comp_apply, h x fun hx => hz ⟨x, hx, rfl⟩, id]
    · exact Function.extend_apply' _ _ _ hz'

/-- A homeomorphism that keeps the strata in both directions is an embedding. -/
theorem isStratifiedEmbedding_of_keepsAt {e : X ≃ₜ Y} (h : ∀ x, D.KeepsAt E e x)
    (h' : ∀ y, E.KeepsAt D e.symm y) : D.IsStratifiedEmbedding E e where
  isEmbedding := e.isEmbedding
  keepsAt := h
  isPL_symm x := by
    obtain ⟨u, hu, A, hA⟩ := (h' (e x)).isPL
    refine ⟨e ⁻¹' u, e.continuous.continuousAt hu, A, fun y hy => ?_⟩
    obtain ⟨a, ha, hay⟩ := hA (e y) hy
    exact ⟨a, ha, by simpa using hay⟩

/-- A homeomorphism with compact support that keeps the strata is carried along an open embedding.
-/
theorem exists_spread [T2Space Y] {f : X → Y} (hf : IsOpenMap f) (hk : D.IsStratifiedEmbedding E f)
    {Φ : X ≃ₜ X} (hΦ : D.IsStratifiedEmbedding D Φ) {Q : Set X} (hQ : IsCompact Q)
    (h : ∀ x ∉ Q, Φ x = x) : ∃ Ψ : Y ≃ₜ Y, E.IsStratifiedEmbedding E Ψ ∧
      (∀ x, Ψ (f x) = f (Φ x)) ∧ ∀ y ∉ range f, Ψ y = y := by
  have hi := hk.isEmbedding.injective
  have h₁ := hk.keepsAt_extend hf hΦ.keepsAt hQ h
  have h₂ := hk.keepsAt_extend hf (g := Φ.symm) (fun x => by
    have := (hΦ.keepsAt (Φ.symm x)).symm Φ.isOpenEmbedding Φ.symm_apply_apply (hΦ.isPL_symm _)
    rwa [Φ.apply_symm_apply] at this) hQ fun x hx => Φ.symm_apply_eq.2 (h x hx).symm
  have key {g g' : X → X} (hg : Function.LeftInverse g' g) :
      Function.LeftInverse (Function.extend f (f ∘ g') id) (Function.extend f (f ∘ g) id) :=
    fun y => by
      by_cases hy : ∃ x, f x = y
      · obtain ⟨x, rfl⟩ := hy
        rw [hi.extend_apply, Function.comp_apply, hi.extend_apply, Function.comp_apply, hg]
      · rw [Function.extend_apply' _ _ _ hy, id, Function.extend_apply' _ _ _ hy, id]
  let Ψ : Y ≃ₜ Y :=
    { toFun := Function.extend f (f ∘ Φ) id
      invFun := Function.extend f (f ∘ Φ.symm) id
      left_inv := key Φ.symm_apply_apply
      right_inv := key Φ.apply_symm_apply
      continuous_toFun := continuous_iff_continuousAt.2 fun y => (h₁ y).continuousAt.self_of_nhds
      continuous_invFun := continuous_iff_continuousAt.2 fun y => (h₂ y).continuousAt.self_of_nhds }
  exact ⟨Ψ, isStratifiedEmbedding_of_keepsAt h₁ h₂, fun x => hi.extend_apply _ _ x,
    fun y hy => Function.extend_apply' _ _ _ hy⟩

end DefectTQFT.Coordinates
