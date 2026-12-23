/-
Fibres and parts of homotopy pullback squares.
-/
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers

/-!
# Fibres and parts of homotopy pullback squares

Over points, a map of homotopy pullback squares given by Kan fibrations has a homotopy pullback
square of fibres.  A square mapped by homotopy monomorphisms to a homotopy pullback square is one
too, as soon as a point of the top corner whose two images lie in the parts lies in the part.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_fibres`
* `HigherCat.Bridge.isWeakEquivalence_of_diag`: a homotopy monomorphism meeting every component
  is a weak equivalence.
* `HigherCat.Bridge.isHomotopyPullback_of_parts`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

variable {A B C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]

/-- A map followed by a homotopy monomorphism is one exactly when it is one itself. -/
theorem isHomotopyPullback_diag_of_comp [SSet.KanComplex C] {r : A ⟶ B} {s : B ⟶ C}
    (hs : IsHomotopyPullback (𝟙 B) (𝟙 B) s s)
    (h : IsHomotopyPullback (𝟙 A) (𝟙 A) (r ≫ s) (r ≫ s)) :
    IsHomotopyPullback (𝟙 A) (𝟙 A) r r := by
  have hid : IsHomotopyPullback r (𝟙 A) (𝟙 B) r :=
    (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left r)
  have T : IsHomotopyPullback r (𝟙 A) s (r ≫ s) := by
    have := (isHomotopyPullback_paste_iff hs (c := r) (d := 𝟙 A) (h := r) (by simp)).1 hid
    rwa [Category.comp_id] at this
  exact (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 T)
    (c := 𝟙 A) (d := 𝟙 A) (h := r) rfl).2 (by rw [Category.comp_id]; exact h)

/-- A homotopy monomorphism is injective on components. -/
theorem mapπ₀_injective_of_diag {f : A ⟶ B} (hf : IsHomotopyPullback (𝟙 A) (𝟙 A) f f) :
    Function.Injective (SSet.mapπ₀ f) := by
  intro x y hxy
  induction x using SSet.π₀.rec with | _ u => ?_
  induction y using SSet.π₀.rec with | _ v => ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hxy
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hxy
  obtain ⟨q, hq₀, hq₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  have hc : ∀ z : A _⦋0⦌, SSet.yonedaEquiv.symm z ≫ f = SSet.const (f.app _ z) := fun z => by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  let w : (hoPullback f f) _⦋0⦌ := SSet.yonedaEquiv (hoPullback.mk (f := f) (g := f)
    (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm v) q (by rw [hq₀, hc]) (by rw [hq₁, hc]))
  obtain ⟨c, hw⟩ := hf.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk w)
  have h₁ := congrArg (SSet.mapπ₀ (hoPullback.fst f f)) hw
  have h₂ := congrArg (SSet.mapπ₀ (hoPullback.snd f f)) hw
  rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_fst, SSet.mapπ₀_id_apply, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, hoPullback.mk_fst, Equiv.apply_symm_apply] at h₁
  rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_snd, SSet.mapπ₀_id_apply, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, hoPullback.mk_snd, Equiv.apply_symm_apply] at h₂
  exact h₁.symm.trans h₂

/-- A homotopy monomorphism which meets every component is a weak equivalence. -/
theorem isWeakEquivalence_of_diag {f : A ⟶ B} (hf : IsHomotopyPullback (𝟙 A) (𝟙 A) f f)
    (hs : Function.Surjective (SSet.mapπ₀ f)) : IsWeakEquivalence f := by
  have := kanComplex_hoPullback f (𝟙 B)
  have := fibration_hoPullback_snd f (𝟙 B)
  let E := hoPullback f (𝟙 B)
  let p : E ⟶ B := hoPullback.snd f (𝟙 B)
  let j : A ⟶ E := hoPullback.lift (a := 𝟙 A) (b := f) (by simp)
  have hj : IsWeakEquivalence j := isWeakEquivalence_hoPullback_lift_id f
  have hjp : j ≫ p = f := hoPullback.lift_snd _
  have hp : IsHomotopyPullback (𝟙 E) (𝟙 E) p p :=
    (isHomotopyPullback_diag_iff_of_isWeakEquivalence hj (isWeakEquivalence_id B)
      ((Category.comp_id _).trans hjp.symm)).1 hf
  -- the kernel pair of the fibration projects by a trivial fibration
  have : Fibration (pullback.fst p p) :=
    fibration_of_isPullback (IsPullback.of_hasPullback p p).flip
  have : SSet.KanComplex (pullback p p) := isFibrant_of_fibration (pullback.fst p p)
  have hd : IsWeakEquivalence (pullback.lift (𝟙 E) (𝟙 E) rfl : E ⟶ pullback p p) := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (IsPullback.of_hasPullback p p)) ?_
    rw [hoPullback.comp_lift]
    convert hp.isWeakEquivalence_lift using 1
    exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hfst : IsWeakEquivalence (pullback.fst p p) :=
    IsWeakEquivalence.of_comp_left hd (by rw [pullback.lift_fst]; exact isWeakEquivalence_id E)
  -- every simplex downstairs lifts
  have hlift : ∀ (n : ℕ) (b : Δ[n] ⟶ B), ∃ a : Δ[n] ⟶ E, a ≫ p = b := by
    intro n b
    obtain ⟨x, hx⟩ := hs (SSet.π₀.mk (b.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
    rw [SSet.mapπ₀_mk] at hx
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hx
    have hv : ∀ v : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫
          (intervalVertex v : Δ[0] ⟶ Δ[1]) := fun v => (SSet.comp_const _ _).symm
    obtain ⟨G, hG, -⟩ := exists_lift_homotopy p 0
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ SSet.const a ≫ j)
      (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
      (by rw [lift_snd_assoc, hv 0]
          simp only [Category.assoc]
          rw [intervalVertex_zero_comp_edge, hjp, SSet.const_comp])
    obtain ⟨D, hD₀, hD₁⟩ := exists_simplex_deformation.{u} n
    obtain ⟨L, hL, -⟩ := exists_lift_homotopy p 0
      (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G) (D ≫ b)
      (by rw [Category.assoc, hG, lift_snd_assoc, hv 1, Category.assoc,
            intervalVertex_one_comp_edge, SSet.comp_const, reassoc_of% hD₀, SSet.const_comp])
    exact ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ L,
      by rw [Category.assoc, hL, reassoc_of% hD₁]⟩
  refine hjp ▸ hj.comp (isWeakEquivalence_of_rlp_boundary_ι ?_)
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨a, ha⟩ := hlift n b
  obtain ⟨L, hL, hL'⟩ := exists_lift_of_fibration_of_isWeakEquivalence hfst (∂Δ[n])
    (pullback.lift ((∂Δ[n]).ι ≫ a) t (by rw [Category.assoc, ha, sq.w])) a
    (pullback.lift_fst _ _ _)
  refine ⟨⟨⟨L ≫ pullback.snd p p, ?_, ?_⟩⟩⟩
  · rw [reassoc_of% hL, pullback.lift_snd]
  · rw [Category.assoc, ← pullback.condition, reassoc_of% hL', ha]

section Parts

variable {W X Y Z W' X' Y' Z' : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex X]
  [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex W'] [SSet.KanComplex X']
  [SSet.KanComplex Y'] [SSet.KanComplex Z'] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {ηW : W' ⟶ W} {ηX : X' ⟶ X}
  {ηY : Y' ⟶ Y} {ηZ : Z' ⟶ Z}

/-- A square mapped by homotopy monomorphisms into a homotopy pullback square is one if a point
of the top corner lies in the part as soon as its two images do. -/
theorem isHomotopyPullback_of_parts (h : IsHomotopyPullback a b f g)
    (ha : a' ≫ ηX = ηW ≫ a) (hb : b' ≫ ηY = ηW ≫ b) (hf : f' ≫ ηZ = ηX ≫ f)
    (hg : g' ≫ ηZ = ηY ≫ g) (w : a' ≫ f' = b' ≫ g')
    (hW : IsHomotopyPullback (𝟙 _) (𝟙 _) ηW ηW) (hX : IsHomotopyPullback (𝟙 _) (𝟙 _) ηX ηX)
    (hY : IsHomotopyPullback (𝟙 _) (𝟙 _) ηY ηY) (hZ : IsHomotopyPullback (𝟙 _) (𝟙 _) ηZ ηZ)
    (hmem : ∀ (z : W _⦋0⦌) (x : X' _⦋0⦌) (y : Y' _⦋0⦌),
      SSet.π₀.mk (ηX.app _ x) = SSet.π₀.mk (a.app _ z) →
        SSet.π₀.mk (ηY.app _ y) = SSet.π₀.mk (b.app _ z) →
          ∃ z' : W' _⦋0⦌, SSet.π₀.mk (ηW.app _ z') = SSet.π₀.mk z) :
    IsHomotopyPullback a' b' f' g' := by
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f' g'
  let M : hoPullback f' g' ⟶ hoPullback f g := hoPullback.map ηX ηY ηZ hf hg
  have hM : IsHomotopyPullback (𝟙 _) (𝟙 _) M M :=
    isHomotopyPullback_diag_hoPullback_map hf hg hX hY hZ
  have e : hoPullback.lift w ≫ M = ηW ≫ hoPullback.lift h.w := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ ha hb
  refine .of_isWeakEquivalence_lift w (isWeakEquivalence_of_diag
    (isHomotopyPullback_diag_of_comp hM (e ▸ isHomotopyPullback_diag_comp hW
      (isHomotopyPullback_diag_of_isWeakEquivalence h.isWeakEquivalence_lift))) fun c => ?_)
  obtain ⟨z, hz⟩ := h.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.mapπ₀ M c)
  induction c using SSet.π₀.rec with | _ c => ?_
  induction z using SSet.π₀.rec with | _ z => ?_
  have h₁ := congrArg (SSet.mapπ₀ (hoPullback.fst f g)) hz
  have h₂ := congrArg (SSet.mapπ₀ (hoPullback.snd f g)) hz
  rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_fst, ← SSet.mapπ₀_comp_apply, hoPullback.map_fst,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
  rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_snd, ← SSet.mapπ₀_comp_apply, hoPullback.map_snd,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
  obtain ⟨z', hz'⟩ := hmem z _ _ h₁.symm h₂.symm
  refine ⟨SSet.π₀.mk z', mapπ₀_injective_of_diag hM ?_⟩
  rw [← SSet.mapπ₀_comp_apply, e, SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk ηW, hz']
  exact hz

end Parts

section Fibres

variable {W X Y Z W₀ X₀ Y₀ Z₀ W' X' Y' Z' : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex X]
  [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex W₀] [SSet.KanComplex X₀]
  [SSet.KanComplex Y₀] [SSet.KanComplex Z₀]

/-- The fibres over points of a map of homotopy pullback squares given by Kan fibrations form a
homotopy pullback square. -/
theorem isHomotopyPullback_fibres {pW : W ⟶ W₀} {pX : X ⟶ X₀} {pY : Y ⟶ Y₀} {pZ : Z ⟶ Z₀}
    [Fibration pW] [Fibration pX] [Fibration pY] [Fibration pZ] {tW : Δ[0] ⟶ W₀}
    {tX : Δ[0] ⟶ X₀} {tY : Δ[0] ⟶ Y₀} {tZ : Δ[0] ⟶ Z₀} {iW : W' ⟶ W} {qW : W' ⟶ Δ[0]}
    {iX : X' ⟶ X} {qX : X' ⟶ Δ[0]} {iY : Y' ⟶ Y} {qY : Y' ⟶ Δ[0]} {iZ : Z' ⟶ Z}
    {qZ : Z' ⟶ Δ[0]} (sW : IsPullback iW qW pW tW) (sX : IsPullback iX qX pX tX)
    (sY : IsPullback iY qY pY tY) (sZ : IsPullback iZ qZ pZ tZ)
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {a₀ : W₀ ⟶ X₀} {b₀ : W₀ ⟶ Y₀}
    {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀} (h : IsHomotopyPullback a b f g)
    (h₀ : IsHomotopyPullback a₀ b₀ f₀ g₀) (pa : a ≫ pX = pW ≫ a₀) (pb : b ≫ pY = pW ≫ b₀)
    (pf : f ≫ pZ = pX ≫ f₀) (pg : g ≫ pZ = pY ≫ g₀) (ta : tW ≫ a₀ = tX) (tb : tW ≫ b₀ = tY)
    (tf : tX ≫ f₀ = tZ) (tg : tY ≫ g₀ = tZ) {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (ha : a' ≫ iX = iW ≫ a) (hb : b' ≫ iY = iW ≫ b) (hf : f' ≫ iZ = iX ≫ f)
    (hg : g' ≫ iZ = iY ≫ g) : IsHomotopyPullback a' b' f' g' := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have ht : ∀ {K : SSet.{u}} (α β : K ⟶ (Δ[0] : SSet.{u})), α = β :=
    fun α β => SSet.stdSimplex.isTerminalObj₀.hom_ext α β
  have : Fibration qW := fibration_of_isPullback sW
  have : Fibration qX := fibration_of_isPullback sX
  have : Fibration qY := fibration_of_isPullback sY
  have : Fibration qZ := fibration_of_isPullback sZ
  have : SSet.KanComplex W' := isFibrant_of_fibration qW
  have : SSet.KanComplex X' := isFibrant_of_fibration qX
  have : SSet.KanComplex Y' := isFibrant_of_fibration qY
  have : SSet.KanComplex Z' := isFibrant_of_fibration qZ
  have w : a' ≫ f' = b' ≫ g' := sZ.hom_ext
    (by rw [Category.assoc, hf, reassoc_of% ha, h.w, Category.assoc, hg, reassoc_of% hb]) (ht _ _)
  let T := hoPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)
  let N : hoPullback f' g' ⟶ T := hoPullback.map qX qY qZ (ht _ _) (ht _ _)
  let M : hoPullback f' g' ⟶ hoPullback f g := hoPullback.map iX iY iZ hf hg
  let P : hoPullback f g ⟶ hoPullback f₀ g₀ := hoPullback.map pX pY pZ pf pg
  let P₀ : T ⟶ hoPullback f₀ g₀ := hoPullback.map tX tY tZ
    ((Category.id_comp _).trans tf.symm) ((Category.id_comp _).trans tg.symm)
  have wK : M ≫ P = N ≫ P₀ := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ sX.w sY.w sZ.w
  have key : IsWeakEquivalence (hoPullback.lift wK) :=
    isWeakEquivalence_lift_hoPullback_map _ _ _ _ _ _ _ _
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sX)
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sY)
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sZ) wK
  let L₀ : (Δ[0] : SSet.{u}) ⟶ T := hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl
  have hL₀ : IsWeakEquivalence L₀ := isWeakEquivalence_hoPullback_lift_id _
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f₀ g₀
  have := kanComplex_hoPullback f' g'
  have := kanComplex_hoPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 _)
  have eP : pW ≫ hoPullback.lift h₀.w = hoPullback.lift h.w ≫ P := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ pa.symm pb.symm
  have eT : tW ≫ hoPullback.lift h₀.w = L₀ ≫ P₀ := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (ta.trans (Category.id_comp _).symm)
      (tb.trans (Category.id_comp _).symm)
  have hΦ : IsWeakEquivalence (hoPullback.lift sW.w ≫
      hoPullback.map (hoPullback.lift h.w) L₀ (hoPullback.lift h₀.w) eP eT) :=
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sW).comp
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h.isWeakEquivalence_lift hL₀
        h₀.isWeakEquivalence_lift _ _)
  refine .of_isWeakEquivalence_lift w (IsWeakEquivalence.of_comp_right key ?_)
  convert hΦ using 1
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ ha hb
  · rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (ht _ _) (ht _ _)

end Fibres

end HigherCat.Bridge
