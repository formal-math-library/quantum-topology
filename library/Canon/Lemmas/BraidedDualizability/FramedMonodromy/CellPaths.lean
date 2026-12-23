/-
Paths of closed cells with the same cells of a sub-object whose boundary levels are contractible.
-/
import Canon.HigherCat.LoopAction
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.LoopComparisonCell
import Canon.Lemmas.HigherCat.LoopingComponentwise

/-!
# Paths of closed cells through the cells under them

A closed cell keeps the cells of the unit part on its faces and paths to them.  When the unit
part lies in a sub-object that contains every simplex with a vertex in it, closed cells over
that sub-object come from its own closed cells, and when the cell map of a space is a weak
homotopy equivalence of Kan complexes, two paths over one path of cells give equivalent
arrows.

## Main results

* `BraidedDualizability.FFT.isEquivalentObj_pathArrow_of_comp_eq`: paths with the same image
  under a weak homotopy equivalence of Kan complexes give equivalent arrows.
* `BraidedDualizability.FFT.isComponentwiseMono_relLoopingMap`: closed cells relative to a
  componentwise inclusion form one, and which closed cells lie in it is seen on their cells.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.FFT

/-- The arrow of a path of objects: the degenerate arrow at its start with the path at its
target. Its class is the morphism of the path. -/
noncomputable abbrev pathArrow {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}
    (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : (X.homSpace x y).Obj :=
  SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))
    (SSet.const (X.objZero x)) q
    (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
    (by rw [h₀, mapSpace.edgeTarget_σ]) h₁)

/-- Two paths of objects with the same ends and the same image under a weak homotopy equivalence
of Kan complexes give equivalent arrows. -/
theorem isEquivalentObj_pathArrow_of_comp_eq {X : NUpleSimplicialSpace.{u} 1} {x y : X.Obj}
    {C : SSet.{u}}
    [SSet.KanComplex (X.zeroSlice _⦋0⦌)] [SSet.KanComplex C] (T : X.zeroSlice _⦋0⦌ ⟶ C)
    (hT : IsWeakEquivalence T) {q q' : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (h₀' : intervalVertex 0 ≫ q' = SSet.const (X.objZero x))
    (h₁' : intervalVertex 1 ≫ q' = SSet.const (X.objZero y)) (h : q ≫ T = q' ≫ T) :
    IsEquivalentObj (X.homSpace x y) (pathArrow q h₀ h₁) (pathArrow q' h₀' h₁') := by
  let a : Δ[0] ⟶ X.zeroSlice _⦋0⦌ := SSet.const (X.objZero x)
  let b : Δ[0] ⟶ X.zeroSlice _⦋0⦌ := SSet.const (X.objZero y)
  have := kanComplex_stdSimplex_zero.{u}
  let point : ∀ (r : Δ[1] ⟶ X.zeroSlice _⦋0⦌), intervalVertex 0 ≫ r = a →
      intervalVertex 1 ≫ r = b → (Δ[0] ⟶ hoPullback a b) := fun r r₀ r₁ =>
    hoPullback.mk (𝟙 _) (𝟙 _) (pathSpace.ofHom r)
      (by rw [pathSpace.ofHom_ev, Category.id_comp, r₀])
      (by rw [pathSpace.ofHom_ev, Category.id_comp, r₁])
  -- the comparison with the paths in `C`
  let Φ := hoPullback.map (f := a) (g := b) (f' := a ≫ T) (g' := b ≫ T) (𝟙 _) (𝟙 _) T
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hΦ : IsWeakEquivalence Φ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) hT _ _
  have e : SSet.yonedaEquiv (point q h₀ h₁ ≫ Φ) = SSet.yonedaEquiv (point q' h₀' h₁' ≫ Φ) := by
    refine congrArg SSet.yonedaEquiv ?_
    dsimp only [point, Φ]
    rw [hoPullback.mk_map, hoPullback.mk_map]
    refine hoPullback.mk_congr _ _ rfl rfl ?_
    rw [pathSpace.ofHom_map, pathSpace.ofHom_map, h]
  have hπ : SSet.π₀.mk (SSet.yonedaEquiv (point q h₀ h₁)) =
      SSet.π₀.mk (SSet.yonedaEquiv (point q' h₀' h₁')) := by
    refine hΦ.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, e]
  -- the paths between the two ends as arrows at the degenerate arrow
  let S := X.zeroSlice
  let σx : Δ[0] ⟶ S _⦋1⦌ := SSet.const ((S.σ 0).app (op ⦋0⦌) (X.objZero x))
  have hf : a ≫ lift (SSet.const (X.objZero x)) (𝟙 _) =
      σx ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    refine (comp_lift _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    rw [SSet.comp_const, Category.comp_id]
    refine congrArg₂ lift ?_ ?_
    · rw [SSet.const_comp]
      exact congrArg SSet.const (mapSpace.edgeSource_σ S _).symm
    · rw [SSet.const_comp]
      exact congrArg SSet.const (mapSpace.edgeTarget_σ S _).symm
  have hg : b ≫ lift (SSet.const (X.objZero x)) (𝟙 _) =
      𝟙 _ ≫ lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) := by
    rw [comp_lift, SSet.comp_const, Category.comp_id, Category.id_comp]
  let Ψ : hoPullback a b ⟶ mapSpace S (X.objZero x) (X.objZero y) :=
    hoPullback.map σx (𝟙 _) (lift (SSet.const (X.objZero x)) (𝟙 _)) hf hg
  have hv : ∀ (r : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (r₀ : intervalVertex 0 ≫ r = a)
      (r₁ : intervalVertex 1 ≫ r = b), pathArrow r r₀ r₁ =
        (Ψ.app (op ⦋0⦌) (SSet.yonedaEquiv (point r r₀ r₁)) : (X.homSpace x y).Obj) := by
    intro r r₀ r₁
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
    refine Eq.trans ?_ (hoPullback.mk_map _ _ _ _ _ σx (𝟙 _) _ hf hg).symm
    refine hoPullback.mk_congr _ _ ?_ ?_ ?_
    · rw [Category.id_comp]
    · rw [Category.id_comp]
    · rw [pathSpace.ofHom_map, comp_lift, SSet.comp_const, Category.comp_id]
  rw [hv q h₀ h₁, hv q' h₀' h₁']
  exact (SSet.mapπ₀_mk Ψ _).symm.trans ((congrArg (SSet.mapπ₀ Ψ) hπ).trans (SSet.mapπ₀_mk Ψ _))

section Componentwise

/-- A simplex of a homotopy fibre product lies in the image of that of componentwise inclusions
as soon as its first component does, when the second map factors through the inclusion of the
bases. -/
theorem isComponentwiseMono_relHomMap {n : ℕ} {U E X : NUpleSimplicialSpace.{u} (n + 1)}
    {uE : U ⟶ E} {u : U ⟶ X} (i : E ⟶ X) (h : uE ≫ i = 𝟙 U ≫ u)
    (hi : ∀ M, IsComponentwiseMono (i.app M)) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono ((relHomMap (𝟙 U) i h).app L) ∧
      ∀ {W : SSet.{u}} (g : W ⟶ (relHom u).obj L) (a : W ⟶ (E.curry _⦋1⦌).obj L),
        g ≫ hoPullback.fst _ _ = a ≫ ((curryMap i).app (op ⦋1⦌)).app L →
          ∃ g' : W ⟶ (relHom uE).obj L, g' ≫ (relHomMap (𝟙 U) i h).app L = g := by
  have h2 : IsComponentwiseMono
      (((curryMap i).app (op ⦋0⦌) ⊗ₘ (curryMap i).app (op ⦋0⦌)).app L) :=
    IsComponentwiseMono.tensorHom (hi _) (hi _)
  have h₁ : IsComponentwiseMono (((curryMap i).app (op ⦋1⦌)).app L) := hi _
  let G := ((curryMap uE).app (op ⦋0⦌) ⊗ₘ (curryMap uE).app (op ⦋0⦌)).app L
  let f₂ := ((curryMap i).app (op ⦋0⦌) ⊗ₘ (curryMap i).app (op ⦋0⦌)).app L
  let α := ((curryMap i).app (op ⦋1⦌)).app L
  let φ := (relHomMap (𝟙 U) i h).app L
  have hG : G ≫ f₂ = ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app L := by
    refine congrArg (fun t => NatTrans.app t L) (show ((curryMap uE).app (op ⦋0⦌) ⊗ₘ
      (curryMap uE).app (op ⦋0⦌)) ≫ ((curryMap i).app (op ⦋0⦌) ⊗ₘ (curryMap i).app (op ⦋0⦌)) =
        _ from ?_)
    rw [tensorHom_comp_tensorHom, ← NatTrans.comp_app, ← curryMap_comp, h, Category.id_comp]
  have hid : ((curryMap (𝟙 U)).app (op ⦋0⦌) ⊗ₘ (curryMap (𝟙 U)).app (op ⦋0⦌)).app L = 𝟙 _ := by
    rw [curryMap_id]
    simp
  have hends : E.ends.app L ≫ f₂ = α ≫ X.ends.app L :=
    congrArg (fun t => t.app L) (ends_comp_tensorHom i)
  have hbase : G ≫ f₂ = ((curryMap (𝟙 U)).app (op ⦋0⦌) ⊗ₘ (curryMap (𝟙 U)).app (op ⦋0⦌)).app L ≫
      ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app L := by
    rw [hid, Category.id_comp, hG]
  have hfst : φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ α :=
    hoPullback.map_fst α _ f₂ hends hbase
  have hsnd : φ ≫ hoPullback.snd _ _ = hoPullback.snd _ _ :=
    (hoPullback.map_snd α _ f₂ hends hbase).trans
      ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))
  have hpath : φ ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫ (ihom Δ[1]).map f₂ :=
    hoPullback.map_path α _ f₂ hends hbase
  have key : ∀ {W : SSet.{u}} (g : W ⟶ (relHom u).obj L) (a : W ⟶ (E.curry _⦋1⦌).obj L),
      g ≫ hoPullback.fst _ _ = a ≫ α →
        ∃ g' : W ⟶ (relHom uE).obj L, g' ≫ φ = g := by
    intro W g a ha
    let b : W ⟶ (U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj L := g ≫ hoPullback.snd _ _
    let p := g ≫ hoPullback.path _ _
    have hp₁ : pathSpace.incl W 1 ≫ MonoidalClosed.uncurry p = (b ≫ G) ≫ f₂ := by
      refine (pathSpace.comp_ev p 1).symm.trans ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) (hoPullback.condition₁ _ _).symm)).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) hG)).symm
      exact (Category.assoc _ _ _).symm
    obtain ⟨γ, hγ⟩ := h2.exists_lift_homotopy (MonoidalClosed.uncurry p) (b ≫ G) hp₁
    have hmap : MonoidalClosed.curry γ ≫ (ihom Δ[1]).map f₂ = p := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
      exact hγ
    have hev : ∀ j : Fin 2, (MonoidalClosed.curry γ ≫ pathSpace.ev _ j) ≫ f₂ =
        p ≫ pathSpace.ev _ j := fun j => by
      rw [← hmap, Category.assoc, Category.assoc, ← pathSpace.map_ev]
    have c₀ : a ≫ E.ends.app L = MonoidalClosed.curry γ ≫ pathSpace.ev _ 0 := by
      refine h2.eq_of_comp ?_
      refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·)
        (congrArg (fun t => t.app L) (ends_comp_tensorHom i)))).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha.symm)).trans ?_
      refine Eq.trans ?_ (hev 0).symm
      exact ((Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) (hoPullback.condition₀ _ _))).trans (Category.assoc _ _ _).symm
    have c₁ : b ≫ G = MonoidalClosed.curry γ ≫ pathSpace.ev _ 1 :=
      h2.eq_of_comp ((hp₁.symm.trans (pathSpace.comp_ev p 1).symm).trans (hev 1).symm)
    refine ⟨hoPullback.mk a b (MonoidalClosed.curry γ) c₀ c₁, hoPullback.hom_ext ?_ ?_ ?_⟩
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfst)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ α) (hoPullback.mk_fst _ _ _ _ _)).trans ha.symm))
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsnd)).trans
        (hoPullback.mk_snd _ _ _ _ _)
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hpath)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans hmap))
  refine ⟨⟨fun q z z' e => ?_, fun q z v hv => ?_⟩, key⟩
  · obtain ⟨q⟩ := q
    induction q using SimplexCategory.rec with | _ l => ?_
    apply SSet.yonedaEquiv.symm.injective
    have e' : SSet.yonedaEquiv.symm z ≫ φ = SSet.yonedaEquiv.symm z' ≫ φ :=
      (yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm e).trans (yonedaEquiv_symm_comp z' _).symm)
    refine hoPullback.hom_ext (h₁.eq_of_comp ?_) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfst.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfst).trans
            (Category.assoc _ _ _).symm)))))
    · exact (congrArg (_ ≫ ·) hsnd.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) e').trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsnd))))
    · apply MonoidalClosed.uncurry_injective
      refine h2.eq_of_comp ?_
      refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
      refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _)
      refine congrArg MonoidalClosed.uncurry ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hpath.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hpath).trans
            (Category.assoc _ _ _).symm)))))
  · induction q using SimplexCategory.rec with | _ l => ?_
    obtain ⟨a, ha⟩ : (hoPullback.fst _ _).app (op ⦋l⦌) z ∈ Set.range (α.app (op ⦋l⦌)) := by
      refine h₁.2 _ _ v ?_
      obtain ⟨w, hw⟩ := hv
      refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) w, ?_⟩
      rw [← NatTrans.naturality_apply (hoPullback.fst _ _) v.op z]
      exact (congrArg (fun t => t.app (op ⦋0⦌) w) hfst).symm.trans
        (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) hw)
    obtain ⟨g', hg'⟩ := key (SSet.yonedaEquiv.symm z) (SSet.yonedaEquiv.symm a)
      ((yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm ha.symm).trans (yonedaEquiv_symm_comp a _).symm))
    exact ⟨SSet.yonedaEquiv g', (SSet.yonedaEquiv_comp g' _).symm.trans
      ((congrArg SSet.yonedaEquiv hg').trans (Equiv.apply_symm_apply _ _))⟩

/-- For a componentwise inclusion that contains the unit part, the map of closed cells is a
componentwise inclusion, and a map into the closed cells comes from the smaller ones when the
cells under it do. -/
theorem isComponentwiseMono_relLoopingMap :
    ∀ (k : ℕ) {n : ℕ} {U E X : NUpleSimplicialSpace.{u} (n + k)} {uE : U ⟶ E} {u : U ⟶ X}
      (i : E ⟶ X) (h : uE ≫ i = 𝟙 U ≫ u) (_ : ∀ M, IsComponentwiseMono (i.app M))
      (K : Fin n → SimplexCategory),
      IsComponentwiseMono ((relLoopingMap k (𝟙 U) i h).app (op K)) ∧
        ∀ {W : SSet.{u}} (g : W ⟶ (relLooping k u).obj (op K))
          (a : W ⟶ E.obj (op (loopIndex k K))),
          g ≫ relLooping.toCell k u K = a ≫ i.app (op (loopIndex k K)) →
            ∃ g' : W ⟶ (relLooping k uE).obj (op K),
              g' ≫ (relLoopingMap k (𝟙 U) i h).app (op K) = g
  | 0, _, _, _, _, _, _, i, _, hi, K =>
      ⟨hi (op K), fun g a ha => ⟨a, ha.symm.trans (Category.comp_id g)⟩⟩
  | k + 1, n, U, _, _, _, _, i, h, hi, K => by
      have e : (curryMap (𝟙 U)).app (op ⦋1⦌) = 𝟙 _ := by rw [curryMap_id]; rfl
      have h' : relUnit _ ≫ relHomMap (𝟙 U) i h = 𝟙 _ ≫ relUnit _ :=
        (relUnit_comp_relHomMap (𝟙 U) i h).trans (congrArg (· ≫ _) e)
      obtain ⟨hm, hl⟩ := isComponentwiseMono_relLoopingMap k (relHomMap (𝟙 U) i h) h'
        (fun M => (isComponentwiseMono_relHomMap i h hi M).1) K
      have hmap : relLoopingMap (k + 1) (𝟙 U) i h =
          relLoopingMap k (𝟙 _) (relHomMap (𝟙 U) i h) h' :=
        relLoopingMap_congr k (relUnit_comp_relHomMap (𝟙 U) i h) e rfl
      rw [hmap]
      refine ⟨hm, fun g a ha => ?_⟩
      obtain ⟨b, hb⟩ := (isComponentwiseMono_relHomMap i h hi _).2
        (g ≫ relLooping.toCell k (relUnit _) K) a ((Category.assoc _ _ _).trans ha)
      exact hl g b hb.symm

end Componentwise

end BraidedDualizability.FFT
