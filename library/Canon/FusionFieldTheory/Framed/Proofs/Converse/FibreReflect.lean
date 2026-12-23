/-
Adjoint pairs in the fibre of a bisimplicial space over a constant one.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.FusionFieldTheory.Framed.Proofs.Converse.FibreArrows
import Canon.FusionFieldTheory.Framed.Proofs.Converse.SegalArrows
import Canon.HigherCat.Duals.Witnesses.PicardPaths

/-!
# A fibre over a constant base reflects adjoints

Let `π : Z ⟶ K` be a levelwise Kan fibration from a bisimplicial space to a constant one, with
fibre `Y` over a vertex `e`, the second direction of both being Segal. An adjunction in `Z` of a
4-simplex of `Y` is one in `Y`: each of its arrows has the identity of `e` as image, because a
whiskering has an identity face and the triangle identities determine the identifications. A
1-morphism of `Y` with a right adjoint in `Z` has one in `Y`. The loops of the loops of `K` at `e`
are assumed connected; nothing is assumed on the loops.

* `FusionFieldTheory.Converse.isAdjunctionCell_of_fibre`: adjunctions.
* `FusionFieldTheory.Converse.exists_isAdjointPair_of_fibre`: right adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace FusionFieldTheory.Converse

variable {Y Z : SimplicialObject (SimplicialObject SSet.{u})} {K : SSet.{u}} {e : K _⦋0⦌}
  {ι : Y ⟶ Z}
  {π : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)}

/-- The image of a face of an arrow is the image of the arrow: the base is constant. -/
theorem map_face_map_base {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (u : HoArrow (Z _⦋n⦌)) :
    (u.map (Z.map θ.op)).map (π.app (op ⦋k⦌)) = u.map (π.app (op ⦋n⦌)) := by
  rw [HoArrow.map_map]
  exact congrArg (fun f => u.map f)
    ((π.naturality θ.op).trans (Category.comp_id (π.app (op ⦋n⦌))))

variable [SSet.KanComplex K]
  (hπ : ∀ a m, Fibration ((π.app a).app m))
  (hp : ∀ a m, IsPullback ((ι.app a).app m) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((π.app a).app m) (SSet.const e))
  (hY : ∀ a, IsSegalSpace (Y.obj a)) (hZ : ∀ a, IsSegalSpace (Z.obj a))
  (hK : Subsingleton (SSet.π₀ (hoPullback
    (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e) : Δ[0] ⟶ _)
    (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e) : Δ[0] ⟶ _))))

omit [SSet.KanComplex K] in
include hp in
/-- The image of an arrow of the fibre with identity class in `Z` is the identity of `e`. -/
theorem id_map_base (a : SimplexCategoryᵒᵖ) (x : ((Y.obj a) _⦋0⦌) _⦋0⦌) :
    (HoArrow.id (((ι.app a).app (op ⦋0⦌)).app (op ⦋0⦌) x)).map (π.app a) = HoArrow.id e := by
  rw [HoArrow.map_id_arrow, app_fibre_eq (hp a) x]

include hπ hp hY hZ hK in
/-- The fibre reflects composition. -/
theorem isComposite_of_fibre (a : SimplexCategoryᵒᵖ) {u v w : HoArrow (Y.obj a)}
    (h₁ : u.tgt = v.src) (h₂ : w.src = u.src) (h₃ : w.tgt = v.tgt)
    (h : HoArrow.IsComposite (u.map (ι.app a)) (v.map (ι.app a)) (w.map (ι.app a))) :
    HoArrow.IsComposite u v w := by
  obtain ⟨w', hw⟩ := exists_isComposite (hY a) h₁
  have he := (hw.map (ι.app a)).unique_of_isSegalSpace (hZ a) h
  have := hπ a
  obtain ⟨-, hs, ht⟩ := hw.endpoints
  rwa [← hoArrow_fibre_injective (hp a) hK (hs.trans h₂.symm) (ht.trans h₃.symm) he]

include hπ hp hY hZ hK in
/-- An adjunction in `Z` of a 4-simplex of the fibre is an adjunction in the fibre. -/
theorem isAdjunctionCell_of_fibre {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjunctionCell Z (((ι.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)) :
    AdmitsAdjoints.IsAdjunctionCell Y ω := by
  refine (unitCounitCell_iff_adjunctionArrows ω).2 ?_
  obtain ⟨A', B', C', D', T₁, T₂, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA,
    hB, hC, hD, hu, hv, ⟨z₁, hz, hz'⟩, ⟨z₂, hw, hw'⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 h
  simp only [triangleOf_map] at hAs hAt hBs hBt hCs hCt hDs hDt hTs hTt
  simp only [edgeOf_map] at hA hB hC hD hz' hw'
  have hC₁ : IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) := isSegalSpace_const K
  have face : ∀ {W : HoArrow (Z _⦋2⦌)} {i : Fin 3} {x : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌},
      W.map (Z.δ i) = HoArrow.id (((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) →
      W.map (π.app (op ⦋2⦌)) = HoArrow.id e := fun {W i x} hW => by
    rw [← map_face_map_base (SimplexCategory.δ i) W]
    exact (congrArg (fun u => u.map (π.app (op ⦋1⦌))) hW).trans (id_map_base hp _ x)
  have oA := face hA
  have oB := face hB
  have oC := face hC
  have oD := face hD
  have faces : ∀ {W : HoArrow (Z _⦋2⦌)} (i : Fin 3), W.map (π.app (op ⦋2⦌)) = HoArrow.id e →
      (W.map (Z.δ i)).map (π.app (op ⦋1⦌)) = HoArrow.id e := fun {W} i hW =>
    (map_face_map_base (SimplexCategory.δ i) W).trans hW
  have comp : ∀ {u v w : HoArrow (Z _⦋1⦌)}, HoArrow.IsComposite u v w →
      u.map (π.app (op ⦋1⦌)) = HoArrow.id e → v.map (π.app (op ⦋1⦌)) = HoArrow.id e →
      w.map (π.app (op ⦋1⦌)) = HoArrow.id e := fun {u v w} hc hu hv => by
    have := hc.map (π.app (op ⦋1⦌))
    rw [hu, hv] at this
    exact this.unique_of_isSegalSpace hC₁ (HoArrow.isComposite_id (X := (Functor.const SimplexCategoryᵒᵖ).obj K) e)
  have oz₁ := comp hz (faces 1 oA) (faces 1 oB)
  have oz₂ := comp hw (faces 1 oC) (faces 1 oD)
  have oT₁ : T₁.map (π.app (op ⦋2⦌)) = HoArrow.id e := by
    have := hz'.map (π.app (op ⦋1⦌))
    rw [oz₁, id_map_base hp] at this
    rw [← map_face_map_base (SimplexCategory.δ (0 : Fin 3)) T₁]
    exact eq_id_of_isComposite_left hC₁ this
  have oT₂ : T₂.map (π.app (op ⦋2⦌)) = HoArrow.id e := by
    have := hw'.map (π.app (op ⦋1⦌))
    rw [oz₂, id_map_base hp] at this
    rw [← map_face_map_base (SimplexCategory.δ (2 : Fin 3)) T₂]
    exact eq_id_of_isComposite_right hC₁ this
  have := hπ (op ⦋1⦌)
  have := hπ (op ⦋2⦌)
  obtain ⟨A, Aa, Az, rfl⟩ := exists_hoArrow_fibre (hp _) A' hAs hAt oA
  obtain ⟨B, Ba, Bz, rfl⟩ := exists_hoArrow_fibre (hp _) B' hBs hBt oB
  obtain ⟨C, Ca, Cz, rfl⟩ := exists_hoArrow_fibre (hp _) C' hCs hCt oC
  obtain ⟨D, Da, Dz, rfl⟩ := exists_hoArrow_fibre (hp _) D' hDs hDt oD
  obtain ⟨T, Ta, Tz, rfl⟩ := exists_hoArrow_fibre (hp _) T₁ hTs hTt oT₁
  obtain ⟨T', Ua, Uz, rfl⟩ := exists_hoArrow_fibre (hp _) T₂
    (x := triangleOf Y ω 2 3 4) (y := triangleOf Y ω 0 1 2)
    (hT.endpoints.1.symm.trans hTt) (hT'.endpoints.1.trans hTs) oT₂
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (u.map (ι.app (op ⦋2⦌))).map (Z.δ i) = (u.map (Y.δ i)).map (ι.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op ι (SimplexCategory.δ i) u
  have hσ : ∀ u : HoArrow (Y _⦋1⦌),
      ((u.map (ι.app (op ⦋1⦌))).map (Z.δ 1)).map (Z.σ 0) =
        ((u.map (Y.δ 1)).map (Y.σ 0)).map (ι.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map (Z.σ 0)) (HoArrow.map_map_op ι (SimplexCategory.δ 1) u :
      (u.map (ι.app (op ⦋1⦌))).map (Z.δ 1) = (u.map (Y.δ 1)).map (ι.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op ι (SimplexCategory.σ 0) _)
  rw [hδ] at hA hB hC hD
  simp only [hδ, hσ] at hu hv hz hw hz' hw'
  obtain ⟨z, za, zz, rfl⟩ := exists_hoArrow_fibre (hp _) z₁
    (x := edgeOf Y ω 3 4) (y := edgeOf Y ω 1 2)
    (by
      rw [hz.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Aa,
        δ_one_triangleOf ω (by decide) (by decide)])
    (by
      rw [hz.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Bz,
        δ_one_triangleOf ω (by decide) (by decide)]) oz₁
  obtain ⟨w, wa, wz, rfl⟩ := exists_hoArrow_fibre (hp _) z₂
    (x := edgeOf Y ω 0 1) (y := edgeOf Y ω 2 3)
    (by
      rw [hw.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Ca,
        δ_one_triangleOf ω (by decide) (by decide)])
    (by
      rw [hw.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Dz,
        δ_one_triangleOf ω (by decide) (by decide)]) oz₂
  rw [← HoArrow.map_id_arrow] at hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hT
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hT'
  have idm : ∀ {u : HoArrow (Y _⦋1⦌)} {x : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}, u.src = x → u.tgt = x →
      u.map (ι.app (op ⦋1⦌)) =
        HoArrow.id (((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) → u = HoArrow.id x :=
    fun hs ht he => hoArrow_fibre_injective (hp _) hK hs ht
      (he.trans (HoArrow.map_id_arrow _ _).symm)
  have refl₂ := fun {u v w : HoArrow (Y _⦋2⦌)} =>
    isComposite_of_fibre hπ hp hY hZ hK (op ⦋2⦌) (u := u) (v := v) (w := w)
  have refl₁ := fun {u v w : HoArrow (Y _⦋1⦌)} =>
    isComposite_of_fibre hπ hp hY hZ hK (op ⦋1⦌) (u := u) (v := v) (w := w)
  refine ⟨A, B, C, D, T, T', Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz,
    refl₂ (Tz.trans Ua.symm) (HoArrow.src_id _) ((HoArrow.tgt_id _).trans (Ta.trans Uz.symm)) hT,
    refl₂ (Uz.trans Ta.symm) ((HoArrow.src_id _).trans (Tz.trans Ua.symm)) (HoArrow.tgt_id _) hT',
    idm ?_ ?_ hA, idm ?_ ?_ hB, idm ?_ ?_ hC, idm ?_ ?_ hD,
    refl₁ ?_ ?_ ?_ hu, refl₁ ?_ ?_ ?_ hv,
    ⟨z, refl₁ ?_ ?_ ?_ hz, refl₁ ?_ ?_ ?_ hz'⟩,
    ⟨w, refl₁ ?_ ?_ ?_ hw, refl₁ ?_ ?_ ?_ hw'⟩⟩
  all_goals simp (disch := decide) only [HoArrow.src_map, HoArrow.tgt_map, HoArrow.src_id,
      HoArrow.tgt_id,
      Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz, Ua, Uz, za, zz, wa, wz, δ_zero_triangleOf,
      δ_one_triangleOf, δ_two_triangleOf]
  · exact (congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e))
        (δ_zero_triangleOf ω (by decide) (by decide))).trans (σ_zero_δ_one_edgeOf ω 1 2)
  · exact ((congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e))
        (δ_zero_triangleOf ω (by decide) (by decide))).trans (σ_zero_δ_one_edgeOf ω 3 4)).symm

/-- A path in the base of a Kan fibration lifts from a lift of one of its ends. -/
theorem exists_path_lift {E B : SSet.{u}} (q : E ⟶ B) [Fibration q] (i : Fin 2) (γ : Δ[1] ⟶ B)
    (v : E _⦋0⦌) (h : intervalVertex i ≫ γ = SSet.const (q.app _ v)) :
    ∃ ρ : Δ[1] ⟶ E, ρ ≫ q = γ ∧ intervalVertex i ≫ ρ = SSet.const v := by
  obtain ⟨G, hG, hGv⟩ := exists_lift_homotopy q i (SSet.const v : Δ[0] ⟶ E) (snd _ _ ≫ γ)
    (by rw [SSet.const_comp, lift_snd_assoc]; exact h.symm)
  refine ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G, ?_, ?_⟩
  · rw [Category.assoc, hG, lift_snd_assoc, Category.id_comp]
  · rw [← hGv, ← Category.assoc]
    congr 1
    ext : 1
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd]

/-- The two faces of an interval are its ends. -/
theorem δ_yonedaEquiv_interval {E : SSet.{u}} (ρ : Δ[1] ⟶ E) {v w : E _⦋0⦌}
    (hv : intervalVertex 0 ≫ ρ = SSet.const v) (hw : intervalVertex 1 ≫ ρ = SSet.const w) :
    E.δ 1 (SSet.yonedaEquiv ρ) = v ∧ E.δ 0 (SSet.yonedaEquiv ρ) = w :=
  ⟨by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const, hv,
      SSet.yonedaEquiv_const],
    by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, hw,
      SSet.yonedaEquiv_const]⟩

include hπ hp hY hZ hK in
/-- A 1-morphism of the fibre with a right adjoint in `Z` has one in the fibre. -/
theorem exists_isAdjointPair_of_fibre (hk : ∀ a b, SSet.KanComplex ((Z.obj a).obj b))
    {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} {r : ((Z _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair Z (((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) r) :
    ∃ r', AdmitsAdjoints.IsAdjointPair Y f r' := by
  obtain ⟨ω', hω', ⟨ee, hee, hs, ht⟩, -⟩ := h
  let θ := SimplexCategory.mkOfLe (1 : Fin 5) (1 ⊔ 2) le_sup_left
  let d : (Z _⦋4⦌) _⦋0⦌ ⟶ (Z _⦋1⦌) _⦋0⦌ := (Z.map θ.op).app (op ⦋0⦌)
  have hd : d ≫ (π.app (op ⦋1⦌)).app (op ⦋0⦌) = (π.app (op ⦋4⦌)).app (op ⦋0⦌) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌)) (π.naturality θ.op)).trans (Category.comp_id _)
  have hC₁ : IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) := isSegalSpace_const K
  obtain ⟨x, y, c, huu⟩ : ∃ (x y : K _⦋0⦌)
      (c : SSet.π₀ (mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) x y)),
      ee.map (π.app (op ⦋1⦌)) = (⟨x, y, c⟩ : HoArrow ((Functor.const SimplexCategoryᵒᵖ).obj K)) :=
    ⟨_, _, _, rfl⟩
  have hx : x = e := (congrArg HoArrow.src huu).symm.trans
    ((congrArg (((π.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) hs).trans
      (app_fibre_eq (hp _) f))
  have hy : y = ((π.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω' :=
    (congrArg HoArrow.tgt huu).symm.trans
      ((congrArg (((π.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ht).trans
        (congrArg (fun φ => φ.app (op ⦋0⦌) ω') hd))
  obtain rfl := hx.symm
  obtain rfl := hy.symm
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a', p', q', hp₀', hp₁', hq₀', hq₁', hv⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm v)
  obtain rfl := (SSet.yonedaEquiv.symm_apply_eq.1 hv)
  let a : K _⦋0⦌ := a'
  let p : Δ[1] ⟶ K := p'
  let q : Δ[1] ⟶ K := q'
  have hp₀ : intervalVertex 0 ≫ p = SSet.const a := hp₀'
  have hp₁ : intervalVertex 1 ≫ p = SSet.const e := hp₁'
  have hq₀ : intervalVertex 0 ≫ q = SSet.const a := hq₀'
  have hq₁ : intervalVertex 1 ≫ q = SSet.const
      (((π.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω') := hq₁'
  have := hπ (op ⦋4⦌) (op ⦋0⦌)
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := exists_path_lift ((π.app (op ⦋4⦌)).app (op ⦋0⦌)) 1 q ω' hq₁
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, intervalVertex 0 ≫ ρ₁ = SSet.const v₁ :=
    ⟨_, eq_const_yonedaEquiv _⟩
  have hv₁a : ((π.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) v₁ = a := by
    have := (congrArg (intervalVertex 0 ≫ ·) hρ₁).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (π.app (op ⦋4⦌)).app (op ⦋0⦌)) hv₁).trans (SSet.const_comp _ _)))
    have := congrArg SSet.yonedaEquiv (hq₀.symm.trans this)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    exact this.symm
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := exists_path_lift ((π.app (op ⦋4⦌)).app (op ⦋0⦌)) 0 p v₁
    (hp₀.trans (congrArg SSet.const hv₁a.symm))
  obtain ⟨ωZ, hωZ⟩ : ∃ ωZ, intervalVertex 1 ≫ ρ₂ = SSet.const ωZ := ⟨_, eq_const_yonedaEquiv _⟩
  have hωe : ((π.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ωZ = e := by
    have := (congrArg (intervalVertex 1 ≫ ·) hρ₂).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (π.app (op ⦋4⦌)).app (op ⦋0⦌)) hωZ).trans (SSet.const_comp _ _)))
    have := congrArg SSet.yonedaEquiv (hp₁.symm.trans this)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    exact this.symm
  obtain ⟨ω, hω⟩ : ∃ ω, ((ι.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω = ωZ :=
    ⟨SSet.yonedaEquiv ((hp (op ⦋4⦌) (op ⦋0⦌)).lift (SSet.const ωZ) (𝟙 _)
      (by rw [SSet.const_comp, hωe, Category.id_comp])), by
      rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst, SSet.yonedaEquiv_const]⟩
  have hπ₀ : SSet.π₀.mk ω' = SSet.π₀.mk ωZ := by
    have e₁ := π₀_mk_interval ρ₁
    have e₂ := π₀_mk_interval ρ₂
    rw [hv₁, hρ₁', SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e₁
    rw [hρ₂', hωZ, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e₂
    exact e₁.symm.trans e₂
  have hcell : AdmitsAdjoints.IsAdjunctionCell Y ω :=
    isAdjunctionCell_of_fibre hπ hp hY hZ hK
      (hω ▸ HigherCat.Bridge.isAdjunctionCell_of_π₀_eq hk hπ₀ hω')
  have end_d : ∀ {j : Fin 2} {ρ : Δ[1] ⟶ (Z _⦋4⦌) _⦋0⦌} {w : ((Z _⦋4⦌) _⦋0⦌) _⦋0⦌},
      intervalVertex j ≫ ρ = SSet.const w →
        intervalVertex j ≫ ρ ≫ d = SSet.const (d.app (op ⦋0⦌) w) := fun hρ =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ d) hρ)).trans (SSet.const_comp _ _)
  obtain ⟨s₁, s₁'⟩ := δ_yonedaEquiv_interval (ρ₁ ≫ d) (end_d hv₁) (end_d hρ₁')
  obtain ⟨t₁, t₁'⟩ := δ_yonedaEquiv_interval (ρ₂ ≫ d) (end_d hρ₂') (end_d hωZ)
  let L : HoArrow (Z _⦋1⦌) := HoArrow.ofLegs (Z _⦋1⦌) (SSet.yonedaEquiv (ρ₁ ≫ d))
    (SSet.yonedaEquiv (ρ₂ ≫ d)) (s₁.trans t₁.symm)
  let L' : HoArrow (Z _⦋1⦌) := HoArrow.ofLegs (Z _⦋1⦌) (SSet.yonedaEquiv (ρ₂ ≫ d))
    (SSet.yonedaEquiv (ρ₁ ≫ d)) (t₁.trans s₁.symm)
  have hL : L.IsIso := by
    have e₁ := HoArrow.isComposite_ofLegs (X := Z _⦋1⦌) _ _ _ (s₁.trans t₁.symm) (t₁.trans s₁.symm)
    have e₂ := HoArrow.isComposite_ofLegs (X := Z _⦋1⦌) _ _ _ (t₁.trans s₁.symm) (s₁.trans t₁.symm)
    rw [HoArrow.ofLegs_self _ rfl] at e₁ e₂
    exact ⟨⟨L', e₁⟩, ⟨L', e₂⟩⟩
  obtain ⟨g, hg, hgi⟩ := exists_isComposite_isIso (hZ _) hee hL (ht.trans s₁'.symm)
  have sP : (K.δ 1 (SSet.yonedaEquiv p)) = a ∧ K.δ 0 (SSet.yonedaEquiv p) = e :=
    δ_yonedaEquiv_interval p hp₀ hp₁
  have sQ := δ_yonedaEquiv_interval q hq₀ hq₁
  have hLπ : L.map (π.app (op ⦋1⦌)) = HoArrow.ofLegs ((Functor.const SimplexCategoryᵒᵖ).obj K)
      (SSet.yonedaEquiv q) (SSet.yonedaEquiv p) (sQ.1.trans sP.1.symm) := by
    refine (HoArrow.map_ofLegs _ _ _ _).trans (HoArrow.ofLegs_congr ?_ ?_ _ _) <;>
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_) <;>
      rw [Category.assoc, hd]
    exacts [hρ₁, hρ₂]
  have heπ : ee.map (π.app (op ⦋1⦌)) = HoArrow.ofLegs ((Functor.const SimplexCategoryᵒᵖ).obj K)
      (SSet.yonedaEquiv p) (SSet.yonedaEquiv q) (sP.1.trans sQ.1.symm) := by
    refine huu.trans ?_
    refine HoArrow.ofPaths_congr (X := (Functor.const SimplexCategoryᵒᵖ).obj K) ?_
      (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm _ _ _ _ _ _ _ _
    exact sP.1.symm
  have hgπ : g.map (π.app (op ⦋1⦌)) = HoArrow.id e := by
    have hc := hg.map (π.app (op ⦋1⦌))
    rw [hLπ, heπ] at hc
    have := hc.unique_of_isSegalSpace hC₁ (HoArrow.isComposite_ofLegs _ _ _ _ _)
    rwa [HoArrow.ofLegs_self _ sP.2] at this
  have := hπ (op ⦋1⦌)
  obtain ⟨g', ga, gz, rfl⟩ := exists_hoArrow_fibre (hp _) g (x := f) (y := edgeOf Y ω 1 2)
    (hg.endpoints.2.1.trans hs) (by
      rw [hg.endpoints.2.2, ← edgeOf_map, hω]
      exact t₁') hgπ
  have inv : ∀ {w : HoArrow (Z _⦋1⦌)} {x' y' : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌},
      w.src = ((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x' →
      w.tgt = ((ι.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y' →
      w.map (π.app (op ⦋1⦌)) = HoArrow.id e →
      ∃ w' : HoArrow (Y _⦋1⦌), w'.src = x' ∧ w'.tgt = y' ∧ w'.map (ι.app (op ⦋1⦌)) = w :=
    fun h₁ h₂ h₃ => exists_hoArrow_fibre (hp _) _ h₁ h₂ h₃
  have g'iso : g'.IsIso := by
    obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hgi
    constructor
    · have hc := hv.map (π.app (op ⦋1⦌))
      rw [hgπ, HoArrow.src_map, ga, id_map_base hp] at hc
      obtain ⟨v₀, va, vz, rfl⟩ := inv (x' := g'.tgt) (y' := g'.src) hv.endpoints.1.symm
        hv.endpoints.2.2.symm (eq_id_of_isComposite_right hC₁ hc)
      rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hv
      exact ⟨v₀, isComposite_of_fibre hπ hp hY hZ hK _ va.symm (HoArrow.src_id _)
        ((HoArrow.tgt_id _).trans vz.symm) hv⟩
    · have hc := hv'.map (π.app (op ⦋1⦌))
      rw [hgπ, HoArrow.tgt_map, gz, id_map_base hp] at hc
      obtain ⟨v₀, va, vz, rfl⟩ := inv (x' := g'.tgt) (y' := g'.src) hv'.endpoints.2.1.symm
        hv'.endpoints.1 (eq_id_of_isComposite_left hC₁ hc)
      rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hv'
      exact ⟨v₀, isComposite_of_fibre hπ hp hY hZ hK _ vz
        ((HoArrow.src_id _).trans va.symm) (HoArrow.tgt_id _) hv'⟩
  exact ⟨edgeOf Y ω 2 3, ω, hcell, ⟨g', g'iso, ga, gz⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩

end FusionFieldTheory.Converse
