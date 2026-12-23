import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.CounitIdentification

/-!
# Moving counits along squares of invertible arrows

In a complete target a 2-morphism that is a counit after an identification at its target stays
one along an invertible arrow of triangles, when it moves with the long edge of the triangle
through a commuting square.

## Main results

* `CobordismProgram.exists_square_of_factor`
* `CobordismProgram.exists_square_of_paste`
* `CobordismProgram.exists_identification_iff_of_square`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

section Segal

variable {Z : SimplicialObject SSet.{u}}

/-- Dividing two factorisations by their second factors: if `u₀; J₀ = K₀` and `u₁; J₁ = K₁` and
both squares below commute, then so does the square on `u₀` and `u₁`. -/
theorem exists_square_of_factor (hZ : IsSegalSpace Z) {u₀ u₁ J₀ J₁ K₀ K₁ a m n w w' : HoArrow Z}
    (hJ : J₁.IsIso) (h₀ : HoArrow.IsComposite u₀ J₀ K₀) (h₁ : HoArrow.IsComposite u₁ J₁ K₁)
    (hK : HoArrow.IsComposite K₀ n w) (hK' : HoArrow.IsComposite a K₁ w)
    (hJn : HoArrow.IsComposite J₀ n w') (hJm : HoArrow.IsComposite m J₁ w') :
    ∃ z, HoArrow.IsComposite u₀ m z ∧ HoArrow.IsComposite a u₁ z := by
  have e₀ := isComposite_assoc_of_segal hZ h₀ hJn hK
  obtain ⟨p, hp⟩ := exists_isComposite_of_segal hZ (u := u₀) (v := m)
    (e₀.endpoints.1.trans hJm.endpoints.2.1)
  obtain ⟨q, hq⟩ := exists_isComposite_of_segal hZ (u := a) (v := u₁)
    (hK'.endpoints.1.trans h₁.endpoints.2.1)
  have hw : HoArrow.IsComposite p J₁ w := isComposite_assoc_of_segal_symm hZ hp hJm e₀
  have hw' : HoArrow.IsComposite q J₁ w := isComposite_assoc_of_segal_symm hZ hq h₁ hK'
  exact ⟨p, hp, isComposite_left_unique hZ hJ hw hw' ▸ hq⟩

/-- Pasting two squares side by side: if `v₀ = u₀; e₀` and `v₁ = u₁; e₁` and the squares on the
factors commute, then so does the square on `v₀` and `v₁`. -/
theorem exists_square_of_paste (hZ : IsSegalSpace Z) {u₀ u₁ e₀ e₁ v₀ v₁ a m b z w : HoArrow Z}
    (h₀ : HoArrow.IsComposite u₀ e₀ v₀) (h₁ : HoArrow.IsComposite u₁ e₁ v₁)
    (hu : HoArrow.IsComposite u₀ m z) (hu' : HoArrow.IsComposite a u₁ z)
    (he : HoArrow.IsComposite e₀ b w) (he' : HoArrow.IsComposite m e₁ w) :
    ∃ y, HoArrow.IsComposite v₀ b y ∧ HoArrow.IsComposite a v₁ y := by
  obtain ⟨y, hy⟩ := exists_isComposite_of_segal hZ (u := z) (v := e₁)
    (hu'.endpoints.2.2.trans h₁.endpoints.1)
  exact ⟨y, isComposite_assoc_of_segal_symm hZ h₀ he (isComposite_assoc_of_segal hZ hu he' hy),
    isComposite_assoc_of_segal hZ hu' h₁ hy⟩

end Segal

variable {Y : NUpleSimplicialSpace.{0} (1 + 1)}

/-- A counit with an identification at its target moves forwards along a square over an invertible
arrow of triangles. -/
theorem exists_identification_move (hY : IsCompleteNFoldSegal Y)
    {W : HoArrow (pairLevels Y _⦋2⦌)} {b v₀ v₁ w : HoArrow (pairLevels Y _⦋1⦌)}
    (hW : W.IsIso) (hb : b.IsIso) (h₀ : HoArrow.IsComposite v₀ b w)
    (h₁ : HoArrow.IsComposite (W.map ((pairLevels Y).δ 1)) v₁ w)
    (h : ∃ q e : HoArrow (pairLevels Y _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v₀ q e ∧
      IsCounitArrow Y hY W.src e) :
    ∃ q e : HoArrow (pairLevels Y _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v₁ q e ∧
      IsCounitArrow Y hY W.tgt e := by
  obtain ⟨q₀, e₀, hq₀, hv₀, htgt, c, ω, η, ε, W₀, v, hadj, hW₀, hs, ht, hv, hε⟩ := h
  have h2 : IsSegalSpace (pairLevels Y _⦋2⦌) := isSegalSpace_pairLevels_obj hY (op ⦋2⦌)
  have h1 : IsSegalSpace (pairLevels Y _⦋1⦌) := isSegalSpace_pairLevels_obj hY (op ⦋1⦌)
  let top := (pairLevels Y).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op
  let a := W.map ((pairLevels Y).δ 1)
  let r := W.map top
  obtain ⟨W', hW'⟩ := exists_isComposite_of_segal h2 (u := W₀) (v := W) ht
  -- the new identification `q = b⁻¹; q₀; r`
  obtain ⟨b', hbb, hbb'⟩ := exists_inverse_of_segal h1 hb
  have hb' : b'.IsIso := by
    refine ⟨⟨b, ?_⟩, b, ?_⟩
    · rwa [show b'.src = b.tgt from hbb'.endpoints.2.1.symm.trans (HoArrow.src_id _)]
    · rwa [show b'.tgt = b.src from hbb.endpoints.2.2.symm.trans (HoArrow.tgt_id _)]
  have hr : e₀.tgt = r.src := htgt.trans rfl
  obtain ⟨s, hs'⟩ := exists_isComposite_of_segal h1 (u := b') (v := q₀)
    (hbb.endpoints.2.2.symm.trans ((HoArrow.tgt_id _).trans
      (h₀.endpoints.1.symm.trans hv₀.endpoints.1)))
  obtain ⟨q, hq⟩ := exists_isComposite_of_segal h1 (u := s) (v := r)
    (hs'.endpoints.2.2.trans (hv₀.endpoints.2.2.symm.trans hr))
  have hqIso : q.IsIso := isIso_of_isComposite_segal h1 hq
    (isIso_of_isComposite_segal h1 hs' hb' hq₀) (hW.map top)
  obtain ⟨e₁, he₁⟩ := exists_isComposite_of_segal h1 (u := v₁) (v := q)
    (h₁.endpoints.2.2.symm.trans (h₀.endpoints.2.2.trans
      ((hbb'.endpoints.2.1.symm.trans (HoArrow.src_id _)).symm.trans
        (hs'.endpoints.2.1.symm.trans hq.endpoints.2.1.symm))))
  -- `a; e₁ = e₀; r`
  obtain ⟨x, hx⟩ := exists_isComposite_of_segal h1 (u := e₀) (v := r) hr
  have hbs : HoArrow.IsComposite b s q₀ := by
    refine isComposite_assoc_of_segal h1 hbb hs' ?_
    rw [← h₀.endpoints.1, hv₀.endpoints.1]
    exact isComposite_id_left_of_segal h1 q₀
  have hwq : HoArrow.IsComposite w q x :=
    isComposite_assoc_of_segal h1 (isComposite_assoc_of_segal_symm h1 h₀ hbs hv₀) hq hx
  have hae : HoArrow.IsComposite a e₁ x := isComposite_assoc_of_segal h1 h₁ he₁ hwq
  -- the moved witness
  obtain ⟨v', hv'⟩ := exists_isComposite_of_segal h1 (u := v) (v := r)
    (hv.endpoints.2.2.trans hr)
  refine ⟨q, e₁, hqIso, he₁, ?_, c, ω, η, ε, W', v', hadj,
    isIso_of_isComposite_segal h2 hW' hW₀ hW, hW'.endpoints.2.1.trans hs, hW'.endpoints.2.2,
    ?_, ?_⟩
  · exact (he₁.endpoints.2.2.trans hq.endpoints.2.2).trans rfl
  · exact isComposite_assoc_of_segal_symm h1 (hW'.map _) hae
      (isComposite_assoc_of_segal h1 hv hx hv')
  · exact isComposite_assoc_of_segal h1 hε (hW'.map top) hv'

/-- Whether an identification at the target makes a 2-morphism a counit does not change along a
square over an invertible arrow of triangles. -/
theorem exists_identification_iff_of_square (hY : IsCompleteNFoldSegal Y)
    {W : HoArrow (pairLevels Y _⦋2⦌)} {b v₀ v₁ w : HoArrow (pairLevels Y _⦋1⦌)}
    (hW : W.IsIso) (hb : b.IsIso) (h₀ : HoArrow.IsComposite v₀ b w)
    (h₁ : HoArrow.IsComposite (W.map ((pairLevels Y).δ 1)) v₁ w) :
    (∃ q e : HoArrow (pairLevels Y _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v₀ q e ∧
      IsCounitArrow Y hY W.src e) ↔
    ∃ q e : HoArrow (pairLevels Y _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v₁ q e ∧
      IsCounitArrow Y hY W.tgt e := by
  refine ⟨exists_identification_move hY hW hb h₀ h₁, fun h => ?_⟩
  have h2 : IsSegalSpace (pairLevels Y _⦋2⦌) := isSegalSpace_pairLevels_obj hY (op ⦋2⦌)
  have h1 : IsSegalSpace (pairLevels Y _⦋1⦌) := isSegalSpace_pairLevels_obj hY (op ⦋1⦌)
  obtain ⟨W', hWW', hW'W⟩ := exists_inverse_of_segal h2 hW
  obtain ⟨b', hbb, hbb'⟩ := exists_inverse_of_segal h1 hb
  have hs : W'.src = W.tgt := hW'W.endpoints.2.1.symm.trans (HoArrow.src_id _)
  have ht : W'.tgt = W.src := hWW'.endpoints.2.2.symm.trans (HoArrow.tgt_id _)
  have hW' : W'.IsIso := ⟨⟨W, by rwa [hs]⟩, W, by rwa [ht]⟩
  have hsb : b'.src = b.tgt := hbb'.endpoints.2.1.symm.trans (HoArrow.src_id _)
  have htb : b'.tgt = b.src := hbb.endpoints.2.2.symm.trans (HoArrow.tgt_id _)
  have hb' : b'.IsIso := ⟨⟨b, by rwa [hsb]⟩, b, by rwa [htb]⟩
  let a' := W'.map ((pairLevels Y).δ 1)
  obtain ⟨z, hz⟩ := exists_isComposite_of_segal h1 (u := v₁) (v := b')
    (h₁.endpoints.2.2.symm.trans (h₀.endpoints.2.2.trans hsb.symm))
  have haw : HoArrow.IsComposite a' w v₁ := by
    refine isComposite_assoc_of_segal h1 (hW'W.map ((pairLevels Y).δ 1)) h₁ ?_
    rw [HoArrow.map_id_arrow, ← HoArrow.tgt_map, h₁.endpoints.1]
    exact isComposite_id_left_of_segal h1 v₁
  have hwb : HoArrow.IsComposite w b' v₀ := by
    refine isComposite_assoc_of_segal_symm h1 h₀ hbb ?_
    rw [← h₀.endpoints.1]
    exact isComposite_id_right_of_segal h1 v₀
  have hav : HoArrow.IsComposite a' v₀ z := isComposite_assoc_of_segal h1 haw hwb hz
  rw [← hs] at h
  simpa only [ht] using exists_identification_move hY hW' hb' hz hav h

end CobordismProgram
