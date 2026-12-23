/-
The nerve of a finite group into a component of the edges at the regular boundary.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.HomEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LiftTransfer
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoopClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.WhiskerRoots
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Generators
import Canon.FusionFieldTheory.Proofs.Core.Presentation
import Canon.FusionFieldTheory.Proofs.Powers.ColourFillers
import Canon.FusionFieldTheory.Proofs.Powers.ColourNerve
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.TensorComplete

/-!
# The nerve of a group into a space of colours

Let a Kan complex be carried by a component equivalence onto edges of a model, a point going to
the component of the regular boundary of a finite tensor category with a fibre functor. Then the
loops at the point composing as a finite group come from a map of the nerve of the group: the
obstruction is killed by whiskering with the fibre functor.

## Main results

* `FusionFieldTheory.Colour.exists_map_over`: the maps over a pair with one side fixed.
* `FusionFieldTheory.Colour.exists_map_nerve_of_edges`: **the map of the nerve.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open HigherCat.Bridge (levelPoint mapPoint pinned pinnedι vertexRows)
open FusionFieldTheory.Dualizable (pairPins levelsMap oneArr)
open CobordismLow.DimensionTwo.DualPart (injective_mapπ₀_of_componentInclusion)
open CobordismLow.DualLink (IsComponentInclusion)
open TensorCat.FinTensorCat (vect)

noncomputable section

namespace FusionFieldTheory.Colour

/-- A weak equivalence followed by a component equivalence is one. -/
theorem isComponentEquivalence_comp_left {X Y Z : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsWeakEquivalence f) (hg : IsComponentEquivalence g) :
    IsComponentEquivalence (f ≫ g) := by
  obtain ⟨K, φ, i, hφ, hi, rfl⟩ := hg
  exact ⟨K, f ≫ φ, i, hf.comp hφ, hi, Category.assoc _ _ _⟩

/-- Boundaries filled in the target of a component equivalence are filled in its source. -/
theorem exists_filler_of_componentEquivalence {X Y : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] {f : X ⟶ Y} (hf : IsComponentEquivalence f) {m : ℕ} (hm : 1 ≤ m)
    (hY : ∀ a : (∂Δ[m] : SSet.{0}) ⟶ Y, ∃ g, ∂Δ[m].ι ≫ g = a)
    (a : (∂Δ[m] : SSet.{0}) ⟶ X) : ∃ g, ∂Δ[m].ι ≫ g = a := by
  obtain ⟨K, φ, i, hφ, hi, rfl⟩ := hf
  have := hi.kanComplex
  refine (hφ.exists_comp_eq_iff ∂Δ[m].ι).2 (fun b => ?_) a
  obtain ⟨g, hg⟩ := hY (b ≫ i)
  have hv : ∀ x : (Δ[m] : SSet.{0}) _⦋0⦌, x ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) :=
    fun x => by simp [SSet.boundary_obj_eq_univ 0 m hm]
  obtain ⟨g', hg'⟩ := hi.exists_lift g fun x =>
    ⟨b.app (op ⦋0⦌) ⟨x, hv x⟩, (congrArg
      (fun k : (∂Δ[m] : SSet.{0}) ⟶ Y => k.app (op ⦋0⦌) ⟨x, hv x⟩) hg).symm⟩
  refine ⟨g', NatTrans.ext (funext fun l => ?_)⟩
  ext y
  exact hi.injective l ((congrArg (fun k : (Δ[m] : SSet.{0}) ⟶ Y =>
      k.app l (∂Δ[m].ι.app l y)) hg').trans
    (congrArg (fun k : (∂Δ[m] : SSet.{0}) ⟶ Y => k.app l y) hg))

/-- **The maps over a pair with one side fixed.** When a pair of maps `f₁`, `f₂` is a weak
equivalence to the product and detects loops of loops, the points over a component equivalence to
the target of `f₁` with the second side in the component of a point form a space weakly equivalent
to its source, whose loops of loops go onto those killed by `f₂`, injectively. -/
theorem exists_map_over {S W X Z : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex W]
    [SSet.KanComplex X] [SSet.KanComplex Z] (f₁ : W ⟶ X) (f₂ : W ⟶ Z)
    (h : IsWeakEquivalence (lift f₁ f₂)) {θ : S ⟶ X} (hθ : IsComponentEquivalence θ)
    {s : S _⦋0⦌} {w : W _⦋0⦌} {x : X _⦋0⦌} {z : Z _⦋0⦌} (hx : f₁.app (op ⦋0⦌) w = x)
    (hz : f₂.app (op ⦋0⦌) w = z) (hs : SSet.π₀.mk (θ.app (op ⦋0⦌) s) = SSet.π₀.mk x)
    (hjoint : ∀ a, loopsAut f₁ hx a = 1 → loopsAut f₂ hz a = 1 → a = 1) :
    ∃ (P : SSet.{0}) (_ : SSet.KanComplex P) (p : P _⦋0⦌) (e : P ⟶ S) (g : P ⟶ W)
      (hg : g.app (op ⦋0⦌) p = w), IsWeakEquivalence e ∧ e.app (op ⦋0⦌) p = s ∧
        Function.Injective (loopsAut g hg) ∧
        ∀ a, a ∈ Set.range (loopsAut g hg) ↔ loopsAut f₂ hz a = 1 := by
  have : SSet.KanComplex (X ⊗ Z) := kanComplex_tensor _ _
  let π := hoPullback.path (lift f₁ f₂) (lift θ (SSet.const z))
  let π₁ := π ≫ (ihom Δ[1]).map (fst X Z)
  let π₂ := π ≫ (ihom Δ[1]).map (snd X Z)
  have : SSet.KanComplex (hoPullback (lift f₁ f₂) (lift θ (SSet.const z))) :=
    kanComplex_hoPullback _ _
  have := kanComplex_pathSpace X
  have := kanComplex_pathSpace Z
  obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (K := X) hs.symm
  let γ := pathSpace.ofHom (SSet.yonedaEquiv.symm E.edge)
  have hγ₀ : γ ≫ pathSpace.ev X 0 = SSet.const x :=
    (pathSpace.ofHom_ev _ _).trans (intervalVertex_zero_comp_edge E)
  have hγ₁ : γ ≫ pathSpace.ev X 1 = SSet.const (θ.app (op ⦋0⦌) s) :=
    (pathSpace.ofHom_ev _ _).trans (intervalVertex_one_comp_edge E)
  let c : Δ[0] ⟶ pathSpace Z := SSet.const z ≫ pathSpace.const Z
  let p₀ := hoPullback.mk (f := lift f₁ f₂) (g := lift θ (SSet.const z))
    (SSet.const w : Δ[0] ⟶ W) (SSet.const s) (pathSpace.pair γ c)
    (by rw [pathSpace.pair_ev, hγ₀, Category.assoc, pathSpace.const_ev, Category.comp_id,
      comp_lift, SSet.const_comp, SSet.const_comp, hx, hz])
    (by rw [pathSpace.pair_ev, hγ₁, Category.assoc, pathSpace.const_ev, Category.comp_id,
      comp_lift, SSet.const_comp, SSet.comp_const])
  have hp : ∀ {T : SSet.{0}} (k : hoPullback (lift f₁ f₂) (lift θ (SSet.const z)) ⟶ T),
      k.app (op ⦋0⦌) (SSet.yonedaEquiv p₀) = SSet.yonedaEquiv (p₀ ≫ k) := fun k =>
    (SSet.yonedaEquiv_comp _ _).symm
  have hg : (hoPullback.fst (lift f₁ f₂) (lift θ (SSet.const z))).app (op ⦋0⦌)
      (SSet.yonedaEquiv p₀) = w := by
    rw [hp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  have hes : (hoPullback.snd (lift f₁ f₂) (lift θ (SSet.const z))).app (op ⦋0⦌)
      (SSet.yonedaEquiv p₀) = s := by
    rw [hp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
  let p := SSet.yonedaEquiv p₀
  let g := hoPullback.fst (lift f₁ f₂) (lift θ (SSet.const z))
  let e := hoPullback.snd (lift f₁ f₂) (lift θ (SSet.const z))
  have he : IsWeakEquivalence e := isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence h _
  have ev₁ : π₁ ≫ pathSpace.ev X 0 = g ≫ f₁ ∧ π₁ ≫ pathSpace.ev X 1 = e ≫ θ := by
    refine ⟨?_, ?_⟩ <;> rw [Category.assoc, pathSpace.map_ev, ← Category.assoc]
    · exact (congrArg (· ≫ fst X Z) (hoPullback.condition₀ _ _).symm).trans
        ((Category.assoc _ _ _).trans (by rw [lift_fst]))
    · exact (congrArg (· ≫ fst X Z) (hoPullback.condition₁ _ _).symm).trans
        ((Category.assoc _ _ _).trans (by rw [lift_fst]))
  have ev₂ : π₂ ≫ pathSpace.ev Z 0 = g ≫ f₂ ∧ π₂ ≫ pathSpace.ev Z 1 = SSet.const z := by
    refine ⟨?_, ?_⟩ <;> rw [Category.assoc, pathSpace.map_ev, ← Category.assoc]
    · exact (congrArg (· ≫ snd X Z) (hoPullback.condition₀ _ _).symm).trans
        ((Category.assoc _ _ _).trans (by rw [lift_snd]))
    · exact (congrArg (· ≫ snd X Z) (hoPullback.condition₁ _ _).symm).trans
        ((Category.assoc _ _ _).trans (by rw [lift_snd, SSet.comp_const]))
  have cong : ∀ {A B : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B] {f f' : A ⟶ B}
      (e : f = f') {a : A _⦋0⦌} {b : B _⦋0⦌} (hf : f.app (op ⦋0⦌) a = b)
      (hf' : f'.app (op ⦋0⦌) a = b) (u : Aut (pathPoint (constantLoop a))),
      loopsAut f hf u = loopsAut f' hf' u := by
    rintro A B _ _ f f' rfl a b hf hf' u
    rfl
  have hg₁ : (g ≫ f₁).app (op ⦋0⦌) p = x := (congrArg (f₁.app (op ⦋0⦌)) hg).trans hx
  have hg₂ : (g ≫ f₂).app (op ⦋0⦌) p = z := (congrArg (f₂.app (op ⦋0⦌)) hg).trans hz
  -- the first side is bijective
  have hb₁ : Function.Bijective (loopsAut (g ≫ f₁) hg₁) := by
    let q := π₁.app (op ⦋0⦌) p
    have congB : ∀ {A B : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B] {f f' : A ⟶ B}
        (_ : f = f') {a : A _⦋0⦌} {b : B _⦋0⦌} (hf : f.app (op ⦋0⦌) a = b)
        (hf' : f'.app (op ⦋0⦌) a = b),
        Function.Bijective (loopsAut f hf) → Function.Bijective (loopsAut f' hf') := by
      rintro A B _ _ f f' rfl a b hf hf' h
      exact h
    have hev₁ : Function.Bijective (loopsAut (π₁ ≫ pathSpace.ev X 1) (s := p) rfl) :=
      congB ev₁.2.symm (congrArg (fun k => k.app (op ⦋0⦌) p) ev₁.2).symm _
        (bijective_loopsAut (isComponentEquivalence_comp_left he hθ) _)
    have hc₁ : ⇑(loopsAut (π₁ ≫ pathSpace.ev X 1) (s := p) rfl) =
        loopsAut (pathSpace.ev X 1) (s := q) rfl ∘ loopsAut π₁ (s := p) (t := q) rfl :=
      funext fun u => loopsAut_comp π₁ (pathSpace.ev X 1) rfl rfl rfl u
    rw [hc₁] at hev₁
    have hπ : Function.Bijective (loopsAut π₁ (s := p) (t := q) rfl) :=
      (Function.Bijective.of_comp_iff' (bijective_loopsAut_ev 1 (p := q) rfl) _).1 hev₁
    have hq : (π₁ ≫ pathSpace.ev X 0).app (op ⦋0⦌) p = x :=
      (congrArg (fun k => k.app (op ⦋0⦌) p) ev₁.1).trans hg₁
    refine congB ev₁.1 hq hg₁ ?_
    have hc₀ : ⇑(loopsAut (π₁ ≫ pathSpace.ev X 0) hq) =
        loopsAut (pathSpace.ev X 0) (s := q) hq ∘ loopsAut π₁ (s := p) (t := q) rfl :=
      funext fun u => loopsAut_comp π₁ (pathSpace.ev X 0) rfl hq hq u
    rw [hc₀]
    exact (bijective_loopsAut_ev 0 hq).comp hπ
  have hπ₂ : π₂.app (op ⦋0⦌) p = (pathSpace.const Z).app (op ⦋0⦌) z := by
    refine (hp π₂).trans ?_
    refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.const z : Δ[0] ⟶ Z) (pathSpace.const Z)).trans
      (congrArg ((pathSpace.const Z).app (op ⦋0⦌)) (SSet.yonedaEquiv_const z)))
    refine congrArg SSet.yonedaEquiv ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans
      (MonoidalClosed.uncurry_injective ?_))
    rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry,
      lift_snd]
  have hk : ∀ u, loopsAut f₂ hz (loopsAut g hg u) = 1 := fun u => by
    have h₀ : (π₂ ≫ pathSpace.ev Z 0).app (op ⦋0⦌) p = z :=
      (congrArg (fun k => k.app (op ⦋0⦌) p) ev₂.1).trans hg₂
    have h₁ : (π₂ ≫ pathSpace.ev Z 1).app (op ⦋0⦌) p = z :=
      (congrArg (fun k => k.app (op ⦋0⦌) p) ev₂.2).trans (const_app_vertex z p)
    rw [← loopsAut_comp g f₂ hg hz hg₂, cong ev₂.1.symm hg₂ h₀,
      loopsAut_ev_eq π₂ hπ₂ 0 1 h₀ h₁, cong ev₂.2 h₁ (const_app_vertex z p)]
    exact loopsAut_const z u
  refine ⟨_, inferInstance, p, e, g, hg, he, hes, fun u v huv => hb₁.1 ?_, fun a => ⟨?_, ?_⟩⟩
  · rw [loopsAut_comp g f₁ hg hx, loopsAut_comp g f₁ hg hx, huv]
  · rintro ⟨u, rfl⟩
    exact hk u
  · intro ha
    obtain ⟨u, hu⟩ := hb₁.2 (loopsAut f₁ hx a)
    rw [loopsAut_comp g f₁ hg hx] at hu
    refine ⟨u, mul_inv_eq_one.1 (hjoint (loopsAut g hg u * a⁻¹) ?_ ?_)⟩
    · rw [map_mul, map_inv, hu, mul_inv_cancel]
    · rw [map_mul, map_inv, hk, ha, inv_one, mul_one]

/-- The levels of a pair of maps form a weak equivalence when the pair does levelwise. -/
theorem isWeakEquivalence_lift_levelsMap {d : ℕ} {V V₁ V₂ : NUpleSimplicialSpace.{0} (d + 2)}
    {g₁ : V ⟶ V₁}
    {g₂ : V ⟶ V₂} (h : ∀ K, IsWeakEquivalence ((lift g₁ g₂).app K)) :
    IsWeakEquivalence (lift ((levelsMap g₁).app (op ⦋0⦌)) ((levelsMap g₂).app (op ⦋0⦌))) := by
  let K := op ((consFunctor (d + 1)).obj (⦋0⦌, zeroIndex (d + 1)))
  have e : (lift g₁ g₂).app K = lift (g₁.app K) (g₂.app K) :=
    CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
  have := h K
  rw [e] at this
  exact this

section Witness

variable {d : ℕ} {W H₁ H₂ H₃ : NUpleSimplicialSpace.{0} (d + 2)}
  [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  [SSet.KanComplex (H₁.zeroSlice _⦋0⦌)] [SSet.KanComplex (H₂.zeroSlice _⦋0⦌)]
  [SSet.KanComplex (H₃.zeroSlice _⦋0⦌)] {g₁ : W ⟶ H₁} {g₂ : W ⟶ H₂} {g₃ : W ⟶ H₃}
  (hW : IsCompleteNFoldSegal W) (hH₁ : IsCompleteNFoldSegal H₁) (hH₂ : IsCompleteNFoldSegal H₂)
  (hH₃ : IsCompleteNFoldSegal H₃) (hg : ∀ K, IsWeakEquivalence ((lift g₁ g₂).app K)) (w : W.Obj)

/-- The classes at the witness with trivial image are those of trivial loops of loops. -/
theorem map_loopClass_eq_id_iff {T : NUpleSimplicialSpace.{0} (d + 2)}
    [SSet.KanComplex (T.zeroSlice _⦋0⦌)] (g : W ⟶ T) (hT : IsCompleteNFoldSegal T)
    (u : Aut (pathPoint (constantLoop (W.objZero w)))) :
    (hoCat.map (homSpaceMap g w w)).map (loopClass w hW (isSegalSpace_const _) u).hom = 𝟙 _ ↔
      loopsAut ((levelsMap g).app (op ⦋0⦌)) (objZero_objMap g w).symm u = 1 := by
  rw [← (sideClass w g hT).map_eq_one_iff, ← map_loopClass w hW g hT u]
  exact ⟨fun e => Iso.ext e, fun e => congrArg Iso.hom e⟩

include hW hH₁ hH₂ hH₃ hg in
/-- **Whiskering at a witness on loops of loops.** When the second and the third side of a witness
detect its automorphisms, those of the third side commute and have roots, and a power of one of
them is the image of one with trivial second side only if it is, the same holds on loops of loops
over a component equivalence to the first side. -/
private theorem exists_map_witness {S : SSet.{0}} [SSet.KanComplex S] {θ : S ⟶ H₁.zeroSlice _⦋0⦌}
    (hθ : IsComponentEquivalence θ) {s : S _⦋0⦌}
    (hs : SSet.π₀.mk (θ.app (op ⦋0⦌) s) = SSet.π₀.mk (H₁.objZero (objMap g₁ w)))
    (hpair : ∀ γ : (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)) ≅ hoCat.mk (W.idHom w),
      (hoCat.map (homSpaceMap g₁ w w)).map γ.hom = 𝟙 _ →
      (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ → γ.hom = 𝟙 _)
    (hdet : ∀ γ : (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)) ≅ hoCat.mk (W.idHom w),
      (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ →
      (hoCat.map (homSpaceMap g₃ w w)).map γ.hom = 𝟙 _ → γ.hom = 𝟙 _) {n : ℕ}
    (hcomm : ∀ a b : Aut ((hoCat.map (homSpaceMap g₃ w w)).obj (hoCat.mk (W.idHom w))),
      a * b = b * a)
    (hroot : ∀ a : Aut ((hoCat.map (homSpaceMap g₃ w w)).obj (hoCat.mk (W.idHom w))),
      ∃ x, x ^ n = a)
    (htors : ∀ a : Aut ((hoCat.map (homSpaceMap g₃ w w)).obj (hoCat.mk (W.idHom w))),
      (∃ γ : Aut (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)),
        (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ ∧
          (hoCat.map (homSpaceMap g₃ w w)).mapAut _ γ = a ^ n) →
      ∃ γ : Aut (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)),
        (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ ∧
          (hoCat.map (homSpaceMap g₃ w w)).mapAut _ γ = a) :
    ∃ (P : SSet.{0}) (_ : SSet.KanComplex P) (p : P _⦋0⦌) (e : P ⟶ S)
      (q : P ⟶ H₃.zeroSlice _⦋0⦌) (hq : q.app (op ⦋0⦌) p = H₃.objZero (objMap g₃ w)),
      IsWeakEquivalence e ∧ e.app (op ⦋0⦌) p = s ∧
        (∀ u, loopsAut q hq u = 1 → u = 1) ∧
        (∀ a b : Aut (pathPoint (constantLoop (H₃.objZero (objMap g₃ w)))), a * b = b * a) ∧
        (∀ a : Aut (pathPoint (constantLoop (H₃.objZero (objMap g₃ w)))), ∃ x, x ^ n = a) ∧
        ∀ x, x ^ n ∈ Set.range (loopsAut q hq) → x ∈ Set.range (loopsAut q hq) := by
  let v := loopClass w hW (isSegalSpace_const _)
  obtain ⟨P, hP, p, e, g, hgp, he, hep, hinj, hrange⟩ := exists_map_over
    ((levelsMap g₁).app (op ⦋0⦌)) ((levelsMap g₂).app (op ⦋0⦌))
    (isWeakEquivalence_lift_levelsMap hg) hθ (objZero_objMap g₁ w).symm (objZero_objMap g₂ w).symm
    hs fun u hu₁ hu₂ => v.injective ((Iso.ext (hpair (v u)
      ((map_loopClass_eq_id_iff hW w g₁ hH₁ u).2 hu₁)
      ((map_loopClass_eq_id_iff hW w g₂ hH₂ u).2 hu₂))).trans (map_one v).symm)
  let f₃ := (levelsMap g₃).app (op ⦋0⦌)
  have hq : (g ≫ f₃).app (op ⦋0⦌) p = H₃.objZero (objMap g₃ w) :=
    (congrArg (f₃.app (op ⦋0⦌)) hgp).trans (objZero_objMap g₃ w).symm
  have hqg : ∀ u, loopsAut (g ≫ f₃) hq u =
      loopsAut f₃ (objZero_objMap g₃ w).symm (loopsAut g hgp u) :=
    loopsAut_comp g f₃ hgp _ hq
  have hk : ∀ u, (hoCat.map (homSpaceMap g₂ w w)).map (v (loopsAut g hgp u)).hom = 𝟙 _ := fun u =>
    (map_loopClass_eq_id_iff hW w g₂ hH₂ _).2 ((hrange _).1 ⟨u, rfl⟩)
  refine ⟨P, hP, p, e, g ≫ f₃, hq, he, hep, fun u hu => hinj ?_,
    fun a b => (sideClass w g₃ hH₃).injective (by rw [map_mul, map_mul, hcomm]),
    fun a => ?_, fun x hx => ?_⟩
  · rw [hqg] at hu
    refine Eq.trans ?_ (map_one _).symm
    refine v.injective ((Iso.ext ?_).trans (map_one v).symm)
    exact hdet _ (hk u) ((map_loopClass_eq_id_iff hW w g₃ hH₃ _).2 hu)
  · obtain ⟨y, hy⟩ := hroot (sideClass w g₃ hH₃ a)
    refine ⟨(sideClass w g₃ hH₃).symm y, (sideClass w g₃ hH₃).injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply, hy]
  · obtain ⟨u, hu⟩ := hx
    rw [hqg] at hu
    have h₁ := (congrArg (sideClass w g₃ hH₃) hu).trans (map_pow (sideClass w g₃ hH₃) x n)
    have h₂ := map_loopClass w hW g₃ hH₃ (loopsAut g hgp u)
    obtain ⟨γ, hγ₂, hγ₃⟩ := htors (sideClass w g₃ hH₃ x)
      ⟨v (loopsAut g hgp u), hk u, h₂.trans h₁⟩
    obtain ⟨γ₀, rfl⟩ := v.surjective γ
    obtain ⟨u', rfl⟩ := (hrange γ₀).2 ((map_loopClass_eq_id_iff hW w g₂ hH₂ γ₀).1 hγ₂)
    refine ⟨u', ?_⟩
    rw [hqg]
    exact (sideClass w g₃ hH₃).injective ((map_loopClass w hW g₃ hH₃ _).symm.trans hγ₃)

end Witness

section WitnessTwo

variable {W H₁ H₂ H₃ : NUpleSimplicialSpace.{0} 2}
  [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  [SSet.KanComplex (H₁.zeroSlice _⦋0⦌)] [SSet.KanComplex (H₂.zeroSlice _⦋0⦌)]
  [SSet.KanComplex (H₃.zeroSlice _⦋0⦌)] {g₁ : W ⟶ H₁} {g₂ : W ⟶ H₂} {g₃ : W ⟶ H₃}
  (hW : IsCompleteNFoldSegal W) (hH₁ : IsCompleteNFoldSegal H₁) (hH₂ : IsCompleteNFoldSegal H₂)
  (hH₃ : IsCompleteNFoldSegal H₃) (hg : ∀ K, IsWeakEquivalence ((lift g₁ g₂).app K)) (w : W.Obj)

include hW hH₁ hH₂ hH₃ hg in
/-- Whiskering at a witness in a space with two directions, read with numerals as dimensions. -/
theorem exists_map_witness_two {S : SSet.{0}} [SSet.KanComplex S] {θ : S ⟶ H₁.zeroSlice _⦋0⦌}
    (hθ : IsComponentEquivalence θ) {s : S _⦋0⦌}
    (hs : SSet.π₀.mk (θ.app (op ⦋0⦌) s) = SSet.π₀.mk (H₁.objZero (objMap g₁ w)))
    (hpair : ∀ γ : (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)) ≅ hoCat.mk (W.idHom w),
      (hoCat.map (homSpaceMap g₁ w w)).map γ.hom = 𝟙 _ →
      (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ → γ.hom = 𝟙 _)
    (hdet : ∀ γ : (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)) ≅ hoCat.mk (W.idHom w),
      (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ →
      (hoCat.map (homSpaceMap g₃ w w)).map γ.hom = 𝟙 _ → γ.hom = 𝟙 _) {n : ℕ}
    (hcomm : ∀ a b : Aut ((hoCat.map (homSpaceMap g₃ w w)).obj (hoCat.mk (W.idHom w))),
      a * b = b * a)
    (hroot : ∀ a : Aut ((hoCat.map (homSpaceMap g₃ w w)).obj (hoCat.mk (W.idHom w))),
      ∃ x, x ^ n = a)
    (htors : ∀ a : Aut ((hoCat.map (homSpaceMap g₃ w w)).obj (hoCat.mk (W.idHom w))),
      (∃ γ : Aut (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)),
        (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ ∧
          (hoCat.map (homSpaceMap g₃ w w)).mapAut _ γ = a ^ n) →
      ∃ γ : Aut (hoCat.mk (W.idHom w) : hoCat (W.homSpace w w)),
        (hoCat.map (homSpaceMap g₂ w w)).map γ.hom = 𝟙 _ ∧
          (hoCat.map (homSpaceMap g₃ w w)).mapAut _ γ = a) :
    ∃ (P : SSet.{0}) (_ : SSet.KanComplex P) (p : P _⦋0⦌) (e : P ⟶ S)
      (q : P ⟶ H₃.zeroSlice _⦋0⦌) (hq : q.app (op ⦋0⦌) p = H₃.objZero (objMap g₃ w)),
      IsWeakEquivalence e ∧ e.app (op ⦋0⦌) p = s ∧
        (∀ u, loopsAut q hq u = 1 → u = 1) ∧
        (∀ a b : Aut (pathPoint (constantLoop (H₃.objZero (objMap g₃ w)))), a * b = b * a) ∧
        (∀ a : Aut (pathPoint (constantLoop (H₃.objZero (objMap g₃ w)))), ∃ x, x ^ n = a) ∧
        ∀ x, x ^ n ∈ Set.range (loopsAut q hq) → x ∈ Set.range (loopsAut q hq) := by
  have key := @exists_map_witness 0 W H₁ H₂ H₃
  dsimp only [Nat.reduceAdd] at key
  exact key hW hH₁ hH₂ hH₃ hg w hθ hs hpair hdet hcomm hroot htors

end WitnessTwo

/-- **The map of the nerve along a map injective on loops of loops.** When a map to a simply
connected space without higher homotopy is injective on loops of loops, with a commutative and
divisible group of them in the target in which the image is closed under roots, loops composing
as a finite group along a component equivalence come from a map of the nerve. -/
theorem exists_map_nerve_of_loopsAut {P S T : SSet.{0}} [SSet.KanComplex P] [SSet.KanComplex S]
    [SSet.KanComplex T] {q : P ⟶ T} {p : P _⦋0⦌} {t : T _⦋0⦌} (hq : q.app (op ⦋0⦌) p = t)
    {e : P ⟶ S} (he : IsComponentEquivalence e) {s : S _⦋0⦌} (hs : e.app (op ⦋0⦌) p = s)
    (hP : ∀ x, SSet.π₀.mk x = SSet.π₀.mk p)
    (hP₄ : ∀ m, 4 ≤ m → ∀ a : (∂Δ[m] : SSet.{0}) ⟶ P, ∃ g, ∂Δ[m].ι ≫ g = a)
    (hT₄ : ∀ m, 4 ≤ m → ∀ a : (∂Δ[m] : SSet.{0}) ⟶ T, ∃ g, ∂Δ[m].ι ≫ g = a)
    (hT : ∀ Q : Δ[1] ⟶ T, (∀ i, intervalVertex i ≫ Q = SSet.const t) →
      ∃ u : Δ[2] ⟶ T, SSet.stdSimplex.δ 2 ≫ u = Q ∧ SSet.stdSimplex.δ 0 ≫ u = SSet.const t ∧
        SSet.stdSimplex.δ 1 ≫ u = SSet.const t)
    (hinj : ∀ u, loopsAut q hq u = 1 → u = 1)
    (hcomm : ∀ a b : Aut (pathPoint (constantLoop t)), a * b = b * a)
    {G : Type} [Group G] [Finite G]
    (hroot : ∀ a : Aut (pathPoint (constantLoop t)), ∃ x, x ^ Nat.card G = a)
    (htors : ∀ x, x ^ Nat.card G ∈ Set.range (loopsAut q hq) → x ∈ Set.range (loopsAut q hq))
    (l : G → (Δ[1] ⟶ S)) (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ)))) :
    ∃ f : nerve (SingleObj G) ⟶ S,
      f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) = s ∧
      ∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
          pathArrow (l γ⁻¹) := by
  obtain ⟨l', hl', hle, hmul'⟩ := exists_loops_lift he hs l hl hmul
  have hclass : ∀ (b : Δ[1] ⟶ loopsAt p),
      (∀ i, intervalVertex i ≫ b = SSet.const (constantLoop p)) →
      ∃ u : Aut (pathPoint (constantLoop p)), HoPoint.arrow u.hom = pathArrow b ∧
        HoPoint.arrow (loopsAut q hq u).hom = pathArrow (b ≫ loopsMap q hq) := fun b hb => by
    obtain ⟨d, hd⟩ := HoPoint.exists_arrow_eq (pathArrow b) (p := pathPoint (constantLoop p))
      (q := pathPoint (constantLoop p))
      ((congrArg SSet.yonedaEquiv (hb 0)).trans (SSet.yonedaEquiv_const _))
      ((congrArg SSet.yonedaEquiv (hb 1)).trans (SSet.yonedaEquiv_const _))
    have := HoPoint.isIso_constSpace d
    refine ⟨asIso d, hd, (arrow_pathsAut _ _ _).trans ?_⟩
    exact (congrArg (HoArrow.map _) hd).trans (pathArrow_map _ _)
  have hsource : ∀ x, IsFromSource q hq (isSegalSpace_const _) x ↔
      x ∈ Set.range (loopsAut q hq) := fun x => by
    constructor
    · rintro ⟨b, hb, hbx⟩
      obtain ⟨u, -, hu⟩ := hclass b hb
      exact ⟨u, Iso.ext (HoPoint.arrow_injective (hu.trans hbx))⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨b, hb₀, hb₁, hb⟩ := exists_pathArrow_eq (K := loopsAt p) (HoPoint.arrow u.hom)
      refine ⟨b, Fin.forall_fin_two.2 ⟨hb₀, hb₁⟩, ?_⟩
      exact (pathArrow_map _ _).symm.trans ((congrArg (HoArrow.map _) hb).trans
        (arrow_pathsAut _ _ _).symm)
  have hfill := exists_filler_hoFiber q hq hP hP₄ hT₄ fun b hb hbq => by
    obtain ⟨u, hu, hu'⟩ := hclass b hb
    have h1 : u = 1 := hinj u (Iso.ext (HoPoint.arrow_injective
      ((hu'.trans hbq).trans (HoPoint.arrow_id _).symm)))
    exact hu.symm.trans ((congrArg (fun u => HoPoint.arrow u.hom) h1).trans
      (HoPoint.arrow_id _))
  obtain ⟨f, hf₀, hf⟩ := exists_map_nerve_hoFiber q hq hT hfill (isSegalSpace_const _) hcomm hroot
    (fun x hx => (hsource x).2 (htors x ((hsource _).1 hx))) l' hl' hmul'
  refine ⟨f ≫ hoFiber.ι q t ≫ e, (congrArg (e.app (op ⦋0⦌)) hf₀).trans hs, fun γ => ?_⟩
  refine Eq.trans ?_ (hle γ⁻¹)
  rw [← pathArrow_map e (l' γ⁻¹), ← hf γ, pathArrow_map]
  refine congrArg pathArrow (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Boundaries filled in the core are filled in the space of objects. -/
theorem exists_filler_zeroSlice {T : NUpleSimplicialSpace.{0} 2} {j : ℕ}
    (hT : IsTruncatedSpace j T.core) [SSet.KanComplex (T.zeroSlice _⦋0⦌)] (m : ℕ)
    (hm : j + 2 ≤ m) (b : (∂Δ[m] : SSet.{0}) ⟶ T.zeroSlice _⦋0⦌) :
    ∃ d, ∂Δ[m].ι ≫ d = b := by
  have : SSet.KanComplex (T.obj (op (zeroIndex 2))) := hT.1
  have : SSet.KanComplex (T.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) :=
    inferInstanceAs (SSet.KanComplex (T.zeroSlice _⦋0⦌))
  have := Converse.isIso_core_to_zeroSlice (X := T)
  exact ((isWeakEquivalence_of_isIso
    (T.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)).exists_comp_eq_iff
      ∂Δ[m].ι).1 (hT.2 m hm) b

/-- Null homotopies of the loops of the core are those of the space of objects. -/
theorem exists_triangle_zeroSlice {T : NUpleSimplicialSpace.{0} 2} {x : T.Obj}
    (h : ∀ Q : Δ[1] ⟶ T.core, (∀ i, intervalVertex i ≫ Q = SSet.const x) →
      ∃ u : Δ[2] ⟶ T.core, SSet.stdSimplex.δ 2 ≫ u = Q ∧ SSet.stdSimplex.δ 0 ≫ u = SSet.const x ∧
        SSet.stdSimplex.δ 1 ≫ u = SSet.const x)
    (Q : Δ[1] ⟶ T.zeroSlice _⦋0⦌) (hQ : ∀ i, intervalVertex i ≫ Q = SSet.const (T.objZero x)) :
    ∃ u : Δ[2] ⟶ T.zeroSlice _⦋0⦌, SSet.stdSimplex.δ 2 ≫ u = Q ∧
      SSet.stdSimplex.δ 0 ≫ u = SSet.const (T.objZero x) ∧
      SSet.stdSimplex.δ 1 ≫ u = SSet.const (T.objZero x) := by
  let j : T.core ⟶ T.zeroSlice _⦋0⦌ := T.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op
  have : IsIso j := Converse.isIso_core_to_zeroSlice (X := T)
  have hj : ∀ {A : SSet.{0}}, (SSet.const x : A ⟶ T.core) ≫ j = SSet.const (T.objZero x) :=
    SSet.const_comp _ _
  obtain ⟨u, hu₂, hu₀, hu₁⟩ := h (Q ≫ inv j) fun i => (cancel_mono j).1
    ((Category.assoc _ _ _).trans ((congrArg (intervalVertex i ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (Q ≫ ·) (IsIso.inv_hom_id j)).trans
        (Category.comp_id _)))).trans ((hQ i).trans hj.symm)))
  exact ⟨u ≫ j, ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hu₂).trans
      ((Category.assoc _ _ _).trans ((congrArg (Q ≫ ·) (IsIso.inv_hom_id j)).trans
        (Category.comp_id _))))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hu₀).trans hj),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hu₁).trans hj)⟩

variable {k : Type} [Field k] [IsAlgClosed k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {ψ : (A.obj (1 : ℕ)).cells 1 ⟶ Y}

/-- **The map of the nerve.** Loops composing as a finite group at a point in the component of
the regular boundary of a finite tensor category with a fibre functor are the edges of a map of
the nerve of the group. -/
theorem exists_map_nerve_of_edges {E : FinTensorCat.{0, 0, 1} k}
    (hE : Simple (𝟙_ E.carrier))
    (hs : ∀ x : 𝟙_ E.carrier ⟶ 𝟙_ E.carrier, ∃ c : k, x = c • 𝟙 (𝟙_ E.carrier))
    {N : FinBimodCat k E (vect k)}
    (c : FinBimodCat.Composite (vectRegular E) N (FinBimodCat.regular (vect k)))
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b)) {S : SSet.{0}} [SSet.KanComplex S]
    {a : S ⟶ ((pinned Y).obj (op ⦋1⦌)) _⦋0⦌} (ha : IsComponentEquivalence a) {s : S _⦋0⦌}
    (h : SSet.π₀.mk (mapPoint (pinnedι Y) (a.app (op ⦋0⦌) s)) = SSet.π₀.mk (mapPoint ψ
      (mapPoint (pinnedι ((A.obj (1 : ℕ)).cells 1)) (oneArr P (vectRegular E)).edge)))
    {G : Type} [Group G] [Finite G] (l : G → (Δ[1] ⟶ S))
    (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ)))) :
    ∃ f : nerve (SingleObj G) ⟶ S,
      f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) = s ∧
      ∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
          pathArrow (l γ⁻¹) := by
  obtain ⟨hs', hne⟩ := exists_eq_smul_id_vectRegular hE hs
  obtain ⟨w, h₁, -, h₃, hdet, hcomm, hroots⟩ := exists_witness_roots P hE hs' hne c
  have hX : IsCompleteNFoldSegal (A.obj (1 : ℕ)) := P.complete
  have hH₁ : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (P.obj (vect k)) (P.obj E)) :=
    isCompleteNFoldSegal_homSpace hX _ _
  have hH₂ : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (P.obj E) (P.obj (vect k))) :=
    isCompleteNFoldSegal_homSpace hX _ _
  have hH₃ : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (P.obj (vect k)) (P.obj (vect k))) :=
    isCompleteNFoldSegal_homSpace hX _ _
  have hW : IsCompleteNFoldSegal
      ((A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E) (P.obj (vect k))) :=
    (isCompleteNFoldSegal_iff_of_levelwise ((A.obj (1 : ℕ)).compEdges _ _ _)
      (kanComplex_compSpace_obj (fun M => hX.2.1 M.unop) _ _ _)
      (fun M => (hH₁.tensor hH₂).2.1 M.unop) (isWeakEquivalence_compEdges_app hX _ _ _)).2
        (hH₁.tensor hH₂)
  have := (isCompleteSegalSpace_zeroSlice hH₁).1.1 0
  have := (isCompleteSegalSpace_zeroSlice hH₂).1.1 0
  have := (isCompleteSegalSpace_zeroSlice hH₃).1.1 0
  have := (isCompleteSegalSpace_zeroSlice hW).1.1 0
  -- the component of the point over the arrows
  let t := ((A.obj (1 : ℕ)).homSpace (P.obj (vect k)) (P.obj E)).objZero
    (objMap ((A.obj (1 : ℕ)).compFirst (P.obj (vect k)) (P.obj E) (P.obj (vect k))) w)
  have ht : SSet.π₀.mk t = SSet.π₀.mk
      (((A.obj (1 : ℕ)).homSpace (P.obj (vect k)) (P.obj E)).objZero (P.one (vectRegular E))) :=
    HigherCat.Bridge.π₀_mk_app_eq _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH₁ _ _).1 h₁)
  obtain ⟨J, hJ, hJt⟩ := Dualizable.exists_componentEquivalence_homEdges
    (fun M => hX.2.1 M.unop) hY hψ t (a.app (op ⦋0⦌) s) (h.trans
      (HigherCat.Bridge.π₀_mk_app_eq ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌))
        (HigherCat.Bridge.π₀_mk_app_eq
          (((pinnedι ((A.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌))
          (HigherCat.Bridge.π₀_mk_app_eq ((pairPins (A.obj (1 : ℕ)) _ _).app (op ⦋0⦌)) ht.symm))))
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := hY _ _
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌) := hY _ _
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  have : SSet.KanComplex (((pinned Y).obj (op ⦋1⦌)) _⦋0⦌) := kanComplex_hoPullback
    (Z := ((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (((HigherCat.Bridge.vertexLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    (Y := discrete.obj (Fin 2 → levelPoint Y 0))
    (((HigherCat.Bridge.markLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌))
  obtain ⟨S₀, i, θ, s₀, hi, his, hconn, hθ, hθs, -⟩ := ha.exists_over hJ hJt.symm
  have := hi.kanComplex
  have := isEquivalence_witnessHomPair hX (P.obj (vect k)) (P.obj E) (P.obj (vect k)) w w
  obtain ⟨P', hP', p, e, q, hq, he, hep, hinj, hcomm', hroot', htors⟩ := exists_map_witness_two
    (g₃ := (A.obj (1 : ℕ)).compComposite (P.obj (vect k)) (P.obj E) (P.obj (vect k)))
    hW hH₁ hH₂ hH₃
    (isWeakEquivalence_compEdges_app hX _ _ _) w hθ hθs
    (fun γ h₁ h₂ => (witnessHomPair (X := A.obj (1 : ℕ)) _ _ _ w w).map_injective
      ((Prod.ext h₁ h₂).trans ((witnessHomPair (X := A.obj (1 : ℕ)) _ _ _ w w).map_id _).symm))
    hdet hcomm (hroots (Nat.card G) Nat.card_pos.ne').1 (hroots (Nat.card G) Nat.card_pos.ne').2
  have : SSet.KanComplex (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).core :=
    hH₃.2.1 _
  refine exists_map_nerve_of_loopsAut hq (e := e ≫ i) ⟨_, e, i, he, hi, rfl⟩
    ((congrArg (i.app (op ⦋0⦌)) hep).trans his) (fun x => ?_)
    (fun m hm => exists_filler_of_componentEquivalence (isComponentEquivalence_comp_left he hθ)
      (by omega) (exists_filler_zeroSlice (Core.isTruncatedSpace_oneHom_core P (vect k) E) m hm))
    (exists_filler_zeroSlice (Core.isTruncatedSpace_oneHom_core P (vect k) (vect k)))
    (fun Q hQ => ?_) hinj hcomm' hroot' htors l hl hmul
  · refine (he.bijective_mapπ₀.1.eq_iff).1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hep]
    refine injective_mapπ₀_of_componentInclusion hi ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hconn, his]
  · exact exists_triangle_zeroSlice (exists_triangle_unit P h₃) Q hQ

end FusionFieldTheory.Colour
