/-
Extension of a homeomorphism of double branched coverings from a dense part of the base.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extension from a dense part of the base

Let two compact spaces lie over one base, each with two sheets off a set `B` and one point over
each point of `B`.  A homeomorphism over a dense part of the base extends to all of it, when
every point of the base has small neighbourhoods that meet this part in a connected set: the
closure of the graph is again a graph.  So coverings of a closed ball are compared on the open
ball.

## Main result

* `BranchedCover.exists_homeomorph_of_dense`.
-/

open Set Topology Filter

noncomputable section

namespace BranchedCover

variable {A A' K : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace K]
  {p : A → K} {p' : A' → K} {B O : Set K}

/-- The part over a dense set is dense. -/
theorem dense_preimage [CompactSpace A] [T2Space K] (hp : Continuous p)
    (hs : Function.Surjective p) (hO : Dense O) (hev : ∀ x ∉ B, IsEvenlyCovered p x (Fin 2))
    (hfib : ∀ x ∈ B, (p ⁻¹' {x}).Subsingleton) : Dense (p ⁻¹' O) := by
  refine fun y => mem_closure_iff.2 fun N hN hy => ?_
  by_cases hB : p y ∈ B
  · have hC : IsClosed (p '' Nᶜ) := (hN.isClosed_compl.isCompact.image hp).isClosed
    have hyC : p y ∉ p '' Nᶜ := by
      rintro ⟨z, hz, hzy⟩
      exact hz (hfib _ hB (show z ∈ p ⁻¹' {p y} from hzy) (show y ∈ p ⁻¹' {p y} from rfl) ▸ hy)
    obtain ⟨x, hxO, hxC⟩ := hO.exists_mem_open hC.isOpen_compl ⟨_, hyC⟩
    obtain ⟨z, rfl⟩ := hs x
    exact ⟨z, by_contra fun hz => hxC ⟨z, hz, rfl⟩, hxO⟩
  · obtain ⟨-, U, hyU, hU, hpU, H, hH⟩ := hev _ hB
    let V : Set (p ⁻¹' U) := Subtype.val ⁻¹' N
    have hV : IsOpen (H '' V) := H.isOpenMap _ (hN.preimage continuous_subtype_val)
    have hVU : IsOpen (Subtype.val '' (Prod.fst '' (H '' V)) : Set K) :=
      hU.isOpenMap_subtype_val _ (isOpenMap_fst _ hV)
    obtain ⟨x, hxO, hxV⟩ := hO.exists_mem_open hVU
      ⟨p y, (H ⟨y, hyU⟩).1, ⟨_, ⟨⟨y, hyU⟩, hy, rfl⟩, rfl⟩, hH _⟩
    obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ := hxV
    exact ⟨z, hz, by rwa [mem_preimage, ← hH z]⟩

/-- Over a point off `B` the limits of the graph of a homeomorphism over a dense part are
unique. -/
theorem unique_of_mem_closure_graph {y : A} (hB : p y ∉ B)
    (hev : ∀ x ∉ B, IsEvenlyCovered p x (Fin 2)) (hev' : ∀ x ∉ B, IsEvenlyCovered p' x (Fin 2))
    (hconn : ∀ x, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ O))
    (φ : (p ⁻¹' O) ≃ₜ (p' ⁻¹' O)) (hφ : ∀ z, p' (φ z) = p z) {y₁ y₂ : A'}
    (e₁ : p' y₁ = p y) (e₂ : p' y₂ = p y)
    (h₁ : (y, y₁) ∈ closure (range fun z : p ⁻¹' O => ((z : A), (φ z : A'))))
    (h₂ : (y, y₂) ∈ closure (range fun z : p ⁻¹' O => ((z : A), (φ z : A')))) : y₁ = y₂ := by
  obtain ⟨-, U, hyU, hU, hpU, H, hH⟩ := hev _ hB
  obtain ⟨-, U', hyU', hU', hpU', H', hH'⟩ := hev' _ hB
  obtain ⟨W, hW, hWU, hWO⟩ :=
    hconn _ (U ∩ U') ((hU.inter hU').mem_nhds ⟨hyU, hyU'⟩)
  obtain ⟨V, hVW, hV, hyV⟩ := mem_nhds_iff.1 hW
  set i := (H ⟨y, hyU⟩).2 with hi
  -- the sheet over the sheet of `y`
  let g : ↥(W ∩ O) → p ⁻¹' O := fun w =>
    ⟨(H.symm (⟨w, (hWU w.2.1).1⟩, i) : A), by
      rw [mem_preimage, ← hH, H.apply_symm_apply]
      exact w.2.2⟩
  have hg : ∀ w, p (g w) = w := fun w => by
    show p (H.symm _ : A) = _
    rw [← hH, H.apply_symm_apply]
  have hgc : Continuous g := by
    refine (continuous_subtype_val.comp (H.symm.continuous.comp ?_)).subtype_mk _
    exact (continuous_subtype_val.subtype_mk _).prodMk continuous_const
  let j : ↥(W ∩ O) → Fin 2 := fun w => (H' ⟨φ (g w), by
    rw [mem_preimage, hφ, hg]
    exact (hWU w.2.1).2⟩).2
  have hjc : Continuous j :=
    continuous_snd.comp (H'.continuous.comp ((continuous_subtype_val.comp
      (φ.continuous.comp hgc)).subtype_mk _))
  have : PreconnectedSpace ↥(W ∩ O) := isPreconnected_iff_preconnectedSpace.1 hWO
  -- near `(y, y')` the graph stays in that sheet
  have key : ∀ y' (e : p' y' = p y), (y, y') ∈ closure
      (range fun z : p ⁻¹' O => ((z : A), (φ z : A'))) →
      ∃ w, j w = (H' ⟨y', show p' y' ∈ U' from e ▸ hyU'⟩).2 := by
    intro y' e h'
    set k := (H' ⟨y', show p' y' ∈ U' from e ▸ hyU'⟩).2 with hk
    have hN : IsOpen ((Subtype.val '' (H ⁻¹' ((Subtype.val ⁻¹' V) ×ˢ {i})) : Set A) ×ˢ
        (Subtype.val '' (H' ⁻¹' (univ ×ˢ {k})) : Set A')) :=
      (hpU.isOpenMap_subtype_val _
        (((hV.preimage continuous_subtype_val).prod (isOpen_discrete _)).preimage
          H.continuous)).prod (hpU'.isOpenMap_subtype_val _
        ((isOpen_univ.prod (isOpen_discrete _)).preimage H'.continuous))
    obtain ⟨_, ⟨⟨a, ha, hza⟩, b, hb, hzb⟩, z, rfl⟩ := mem_closure_iff.1 h' _ hN
      ⟨⟨⟨y, hyU⟩, ⟨show ((H _).1 : K) ∈ V from (hH _).symm ▸ hyV, hi.symm⟩, rfl⟩,
        ⟨y', show p' y' ∈ U' from e ▸ hyU'⟩, ⟨trivial, hk.symm⟩, rfl⟩
    have haV : p a ∈ V := by rw [← hH]; exact ha.1
    let w : ↥(W ∩ O) := ⟨p a, hVW haV, by rw [hza]; exact z.2⟩
    refine ⟨w, ?_⟩
    have hgw : g w = z := by
      refine Subtype.ext (Eq.trans ?_ hza)
      show (H.symm _ : A) = _
      congr 1
      rw [H.symm_apply_eq]
      exact Prod.ext (Subtype.ext (hH a).symm) (ha.2 : (H a).2 = i).symm
    show (H' ⟨φ (g w), _⟩).2 = k
    rw [← (hb.2 : (H' b).2 = k)]
    congr 2
    exact Subtype.ext ((congrArg (fun z => (φ z : A')) hgw).trans hzb.symm)
  obtain ⟨w₁, k₁⟩ := key y₁ e₁ h₁
  obtain ⟨w₂, k₂⟩ := key y₂ e₂ h₂
  have h3 : H' ⟨y₁, show p' y₁ ∈ U' from e₁ ▸ hyU'⟩ = H' ⟨y₂, show p' y₂ ∈ U' from e₂ ▸ hyU'⟩ := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [hH', hH', e₁, e₂]
    · rw [← k₁, ← k₂]
      exact PreconnectedSpace.constant inferInstance hjc
  exact congrArg Subtype.val (H'.injective h3)

/-- **Extension from a dense part.**  A homeomorphism over a dense part of the base between two
compact spaces over it, with two sheets off `B` and one point over each point of `B`, extends to
a homeomorphism over the base. -/
theorem exists_homeomorph_of_dense [CompactSpace A] [CompactSpace A'] [T2Space A] [T2Space A']
    [T2Space K] (hp : Continuous p) (hp' : Continuous p') (hs : Function.Surjective p)
    (hs' : Function.Surjective p') (hO : Dense O)
    (hev : ∀ x ∉ B, IsEvenlyCovered p x (Fin 2)) (hev' : ∀ x ∉ B, IsEvenlyCovered p' x (Fin 2))
    (hfib : ∀ x ∈ B, (p ⁻¹' {x}).Subsingleton) (hfib' : ∀ x ∈ B, (p' ⁻¹' {x}).Subsingleton)
    (hconn : ∀ x, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ O))
    (φ : (p ⁻¹' O) ≃ₜ (p' ⁻¹' O)) (hφ : ∀ z, p' (φ z) = p z) :
    ∃ Φ : A ≃ₜ A', (∀ y, p' (Φ y) = p y) ∧ ∀ z : p ⁻¹' O, Φ z = φ z := by
  let G : Set (A × A') := closure (range fun z : p ⁻¹' O => ((z : A), (φ z : A')))
  have hG : ∀ w ∈ G, p' w.2 = p w.1 := fun w hw => by
    refine closure_minimal ?_ (isClosed_eq (hp'.comp continuous_snd) (hp.comp continuous_fst)) hw
    rintro _ ⟨z, rfl⟩
    exact hφ z
  have hGc : IsCompact G := isClosed_closure.isCompact
  have hfst : ∀ y, ∃ y', (y, y') ∈ G := fun y => by
    have h1 : IsClosed (Prod.fst '' G) := (hGc.image continuous_fst).isClosed
    obtain ⟨⟨_, y'⟩, hy', rfl⟩ : y ∈ Prod.fst '' G := closure_minimal (fun z hz =>
      (⟨((z : A), (φ ⟨z, hz⟩ : A')), subset_closure ⟨⟨z, hz⟩, rfl⟩, rfl⟩ : z ∈ Prod.fst '' G)) h1
        (dense_preimage hp hs hO hev hfib y)
    exact ⟨y', hy'⟩
  have hsnd : ∀ y', ∃ y, (y, y') ∈ G := fun y' => by
    have h1 : IsClosed (Prod.snd '' G) := (hGc.image continuous_snd).isClosed
    obtain ⟨⟨y, _⟩, hy, rfl⟩ : y' ∈ Prod.snd '' G := closure_minimal (fun z hz =>
      (⟨((φ.symm ⟨z, hz⟩ : A), z), subset_closure ⟨φ.symm ⟨z, hz⟩, by simp⟩, rfl⟩ :
        z ∈ Prod.snd '' G)) h1 (dense_preimage hp' hs' hO hev' hfib' y')
    exact ⟨y, hy⟩
  have hu : ∀ {y y₁ y₂}, (y, y₁) ∈ G → (y, y₂) ∈ G → y₁ = y₂ := fun {y y₁ y₂} h₁ h₂ => by
    by_cases hB : p y ∈ B
    · exact hfib' _ hB (hG _ h₁) (hG _ h₂)
    · exact unique_of_mem_closure_graph hB hev hev' hconn φ hφ (hG _ h₁) (hG _ h₂) h₁ h₂
  have hu' : ∀ {y₁ y₂ y'}, (y₁, y') ∈ G → (y₂, y') ∈ G → y₁ = y₂ := fun {y₁ y₂ y'} h₁ h₂ => by
    have hswap : ∀ {y}, (y, y') ∈ G →
        (y', y) ∈ closure (range fun z : p' ⁻¹' O => ((z : A'), (φ.symm z : A))) := fun h => by
      refine map_mem_closure (f := Prod.swap) continuous_swap h ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨φ z, by simp⟩
    have e₁ : p y₁ = p' y' := (hG _ h₁).symm
    by_cases hB : p' y' ∈ B
    · exact hfib _ hB e₁ (hG _ h₂).symm
    · exact unique_of_mem_closure_graph hB hev' hev hconn φ.symm
        (fun z => by simpa using (hφ (φ.symm z)).symm) e₁ (hG _ h₂).symm (hswap h₁) (hswap h₂)
  have : CompactSpace G := isCompact_iff_compactSpace.1 hGc
  let e₁ : G ≃ A := Equiv.ofBijective (fun w => w.1.1)
    ⟨fun w w' h => Subtype.ext (Prod.ext h (hu (y := w.1.1) w.2 (by rw [show w.1.1 = w'.1.1 from h]; exact w'.2))),
      fun y => ⟨⟨_, (hfst y).choose_spec⟩, rfl⟩⟩
  let e₂ : G ≃ A' := Equiv.ofBijective (fun w => w.1.2)
    ⟨fun w w' h => Subtype.ext (Prod.ext (hu' (y' := w.1.2) w.2 (by rw [show w.1.2 = w'.1.2 from h]; exact w'.2)) h),
      fun y => ⟨⟨_, (hsnd y).choose_spec⟩, rfl⟩⟩
  have hc₁ : Continuous e₁ := continuous_fst.comp continuous_subtype_val
  let E₁ : G ≃ₜ A := hc₁.homeoOfEquivCompactToT2
  have hc₂ : Continuous e₂ := continuous_snd.comp continuous_subtype_val
  let E₂ : G ≃ₜ A' := hc₂.homeoOfEquivCompactToT2
  refine ⟨E₁.symm.trans E₂, fun y => ?_, fun z => ?_⟩
  · show p' (E₂ (E₁.symm y)) = p y
    rw [show E₂ (E₁.symm y) = (E₁.symm y).1.2 from rfl, hG _ (E₁.symm y).2]
    exact congrArg p (E₁.apply_symm_apply y)
  · show (E₁.symm z).1.2 = φ z
    have h1 : E₁.symm (z : A) = ⟨((z : A), (φ z : A')), subset_closure ⟨z, rfl⟩⟩ :=
      E₁.injective (by rw [E₁.apply_symm_apply]; rfl)
    rw [h1]

end BranchedCover
