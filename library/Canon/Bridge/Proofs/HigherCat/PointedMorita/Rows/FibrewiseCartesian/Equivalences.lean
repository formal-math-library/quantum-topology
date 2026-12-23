/-
Equivalences of relative nerves and their lifts along maps of diagrams.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# Equivalences of relative nerves

The equivalences of the relative nerve of a diagram of quasicategories are its coCartesian edges
over isomorphisms. So a map of diagrams which lifts equivalences with given starts at every object
lifts those of the relative nerves.

## Main results

* `Canon.RelativeNerve.isEquivalenceEdge_iff_isIso`
* `Canon.RelativeNerve.exists_lift_mapNat_equivalence`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- The pushed forward degenerate simplices of a vertex at the start of a chain. -/
def pushSimplex {m : ℕ} (b : ComposableArrows I m) (v : (F.obj (b.obj 0)) _⦋0⦌) :
    Simplex F m where
  base := b
  fibre j := (F.obj (b.obj j)).map (SimplexCategory.const ⦋(j : ℕ)⦌ ⦋0⦌ 0).op
    ((F.map (b.map (homOfLE (Fin.zero_le j)))).app _ v)
  compat i j h := by
    refine (NatTrans.naturality_apply (F.map (b.map (homOfLE h))) _ _).trans ?_
    refine Eq.trans ?_ ((F.obj (b.obj j)).map_comp_apply _ _ _)
    rw [show homOfLE (Fin.zero_le j) = homOfLE (Fin.zero_le i) ≫ homOfLE h from rfl, b.map_comp,
      F.map_comp]
    exact congrArg (fun k => (F.obj (b.obj j)).map k _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- Restrictions of pushed forward simplices are pushed forward simplices. -/
theorem pull_pushSimplex {a b : SimplexCategory} (g : a ⟶ b) (c : ComposableArrows I b.len)
    (v : (F.obj (c.obj 0)) _⦋0⦌) :
    (pushSimplex c v).pull g = pushSimplex (c.whiskerLeft g.toOrderHom.monotone.functor)
      ((F.map (c.map (homOfLE (Fin.zero_le (g.toOrderHom 0))))).app _ v) := by
  refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  refine ((F.obj _).map_comp_apply _ _ _).symm.trans ?_
  have h : c.map (homOfLE (Fin.zero_le (g.toOrderHom j))) =
      c.map (homOfLE (Fin.zero_le (g.toOrderHom 0))) ≫
        c.map (homOfLE (g.toOrderHom.monotone (Fin.zero_le j))) := by
    rw [← c.map_comp]
    rfl
  rw [h, F.map_comp]
  exact congrArg (fun k => (F.obj _).map k _)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- Equal chains and equal starts give equal pushed forward simplices. -/
theorem pushSimplex_congr {m : ℕ} {b b' : ComposableArrows I m} (h : b = b')
    {v : (F.obj (b.obj 0)) _⦋0⦌} {v' : (F.obj (b'.obj 0)) _⦋0⦌} (hv : HEq v v') :
    pushSimplex b v = pushSimplex b' v' := by
  subst h
  rw [eq_of_heq hv]

/-- The pushed forward edges are coCartesian. -/
theorem isCocartesianEdge_pushSimplex (b : ComposableArrows I 1) (v : (F.obj (b.obj 0)) _⦋0⦌) :
    IsCocartesianEdge (pushSimplex b v : (relativeNerve F) _⦋1⦌) :=
  SSet.isEquivalenceEdge_of_edge_eq
    (e := SSet.Edge.id ((F.map (b.map (homOfLE (Fin.zero_le (1 : Fin 2))))).app _ v))
    (congrArg (fun k => (F.obj (b.obj 1)).map k _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
    ⟨SSet.Edge.InvStruct.invStructId _⟩

/-- A pushed forward edge over an isomorphism is an equivalence. -/
theorem isEquivalenceEdge_pushSimplex (b : ComposableArrows I 1) (v : (F.obj (b.obj 0)) _⦋0⦌)
    [IsIso (b.map (homOfLE (Fin.zero_le (1 : Fin 2))))] :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (X := relativeNerve F) (pushSimplex (F := F) b v)) := by
  let φ := b.map (homOfLE (Fin.zero_le (1 : Fin 2)))
  let d : ComposableArrows I 1 := ComposableArrows.mk₁ (inv φ)
  let w : (F.obj (d.obj 0)) _⦋0⦌ := (F.map φ).app _ v
  have hi : ∀ {x y : I} (f : x ⟶ y) [IsIso f] (z : (F.obj x) _⦋0⦌),
      (F.map (inv f)).app _ ((F.map f).app _ z) = z := fun f _ z => by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← F.map_comp, IsIso.hom_inv_id,
      F.map_id]
    rfl
  let P : (relativeNerve F) _⦋1⦌ := pushSimplex b v
  let Q : (relativeNerve F) _⦋1⦌ := pushSimplex d w
  let s : (relativeNerve F) _⦋2⦌ := pushSimplex (ComposableArrows.mk₂ φ (inv φ)) v
  let t : (relativeNerve F) _⦋2⦌ := pushSimplex (ComposableArrows.mk₂ (inv φ) φ) w
  have hmap : ∀ {x : I} (z : (F.obj x) _⦋0⦌), (F.map (𝟙 x)).app _ z = z := fun z => by
    rw [F.map_id]
    rfl
  have hs₂ : (relativeNerve F).δ 2 s = P := by
    refine (pull_pushSimplex (SimplexCategory.δ 2) _ _).trans ?_
    refine pushSimplex_congr ?_ ?_
    · refine ComposableArrows.ext₁ rfl rfl ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine heq_of_eq ?_
      exact hmap v
  have hs₀ : (relativeNerve F).δ 0 s = Q := by
    refine (pull_pushSimplex (SimplexCategory.δ 0) _ _).trans ?_
    refine pushSimplex_congr ?_ ?_
    · refine ComposableArrows.ext₁ rfl rfl ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine heq_of_eq ?_
      rfl
  have ht₂ : (relativeNerve F).δ 2 t = Q := by
    refine (pull_pushSimplex (SimplexCategory.δ 2) _ _).trans ?_
    refine pushSimplex_congr ?_ ?_
    · refine ComposableArrows.ext₁ rfl rfl ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine heq_of_eq ?_
      exact hmap w
  have ht₀ : (relativeNerve F).δ 0 t = P := by
    refine (pull_pushSimplex (SimplexCategory.δ 0) _ _).trans ?_
    refine pushSimplex_congr ?_ ?_
    · refine ComposableArrows.ext₁ rfl rfl ?_
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine heq_of_eq ?_
      exact hi φ v
  have hQ₁ : (relativeNerve F).δ 1 Q = (relativeNerve F).δ 0 P := by
    rw [← hs₀, ← hs₂]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) s).symm
  have hQ₀ : (relativeNerve F).δ 0 Q = (relativeNerve F).δ 1 P := by
    rw [← ht₂, ← ht₀]
    exact SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t
  have hs₁ : (relativeNerve F).δ 1 s = (relativeNerve F).σ 0 ((relativeNerve F).δ 1 P) := by
    refine (pull_pushSimplex (SimplexCategory.δ 1) _ _).trans (Eq.symm ?_)
    refine (congrArg ((relativeNerve F).σ 0) (pull_pushSimplex (SimplexCategory.δ 1) b v)).trans ?_
    refine (pull_pushSimplex (SimplexCategory.σ 0) _ _).trans ?_
    refine pushSimplex_congr ?_ ?_
    · refine ComposableArrows.ext₁ rfl rfl ?_
      show b.map (𝟙 0) = 𝟙 _ ≫ (φ ≫ inv φ) ≫ 𝟙 _
      rw [b.map_id]
      simp
    · refine heq_of_eq ?_
      show (F.map (b.map (𝟙 0))).app _ ((F.map (b.map (𝟙 0))).app _ v) =
        (F.map (𝟙 _)).app _ v
      rw [b.map_id, hmap]
  have ht₁ : (relativeNerve F).δ 1 t = (relativeNerve F).σ 0 ((relativeNerve F).δ 1 Q) := by
    refine (pull_pushSimplex (SimplexCategory.δ 1) _ _).trans (Eq.symm ?_)
    refine (congrArg ((relativeNerve F).σ 0) (pull_pushSimplex (SimplexCategory.δ 1) d w)).trans ?_
    refine (pull_pushSimplex (SimplexCategory.σ 0) _ _).trans ?_
    refine pushSimplex_congr ?_ ?_
    · refine ComposableArrows.ext₁ rfl rfl ?_
      show d.map (𝟙 0) = 𝟙 _ ≫ (inv φ ≫ φ) ≫ 𝟙 _
      rw [d.map_id]
      simp; rfl
    · refine heq_of_eq ?_
      show (F.map (d.map (𝟙 0))).app _ ((F.map (d.map (𝟙 0))).app _ w) =
        (F.map (𝟙 _)).app _ w
      rw [d.map_id, hmap]
  exact ⟨{
    inv := SSet.Edge.mk Q hQ₁ hQ₀
    homInvId := SSet.Edge.CompStruct.mk s hs₂ hs₀ (hs₁.trans (SSet.Edge.id_edge _).symm)
    invHomId := SSet.Edge.CompStruct.mk t ht₂ ht₀
      (ht₁.trans ((congrArg _ hQ₁).trans (SSet.Edge.id_edge _).symm)) }⟩

/-- An equivalence lies over an isomorphism. -/
theorem isIso_map_of_isEquivalenceEdge (e : (relativeNerve F) _⦋1⦌)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e)) :
    IsIso (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  obtain ⟨J⟩ := he
  have hf : ∀ (s : (relativeNerve F) _⦋2⦌) (a b c : (relativeNerve F) _⦋1⦌),
      (relativeNerve F).δ 2 s = a → (relativeNerve F).δ 0 s = b → (relativeNerve F).δ 1 s = c →
      IsIso (c.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) →
        IsSplitMono (a.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) ∧
          IsSplitEpi (b.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
    rintro s _ _ _ rfl rfl rfl hc
    let f := s.base.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    let g := s.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
    have hfg : IsIso (f ≫ g) := by rw [← s.base.map_comp]; exact hc
    obtain ⟨k, hk, hk'⟩ := hfg.out
    exact ⟨IsSplitMono.mk' ⟨g ≫ k, (Category.assoc f g k).symm.trans hk⟩,
      IsSplitEpi.mk' ⟨k ≫ f, (Category.assoc k f g).trans hk'⟩⟩
  have hd : ∀ x : (relativeNerve F) _⦋0⦌,
      IsIso (((relativeNerve F).σ 0 x).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := fun x =>
    inferInstanceAs (IsIso (x.base.map (𝟙 _)))
  have h₁ := hf _ _ _ _ J.homInvId.d₂ J.homInvId.d₀ J.homInvId.d₁
    (by rw [SSet.Edge.id_edge]; exact hd _)
  have h₂ := hf _ _ _ _ J.invHomId.d₂ J.invHomId.d₀ J.invHomId.d₁
    (by rw [SSet.Edge.id_edge]; exact hd _)
  have : IsSplitMono (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := h₁.1
  have : IsSplitEpi (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := h₂.2
  exact isIso_of_epi_of_isSplitMono (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2))))

variable [∀ c, SSet.Quasicategory (F.obj c)]

/-- The equivalences are the coCartesian edges over isomorphisms. -/
theorem isEquivalenceEdge_iff_isIso (e : (relativeNerve F) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) ↔
      IsIso (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) ∧ IsCocartesianEdge e := by
  have := quasicategory_relativeNerve F fun c => ‹∀ c, SSet.Quasicategory (F.obj c)› c
  suffices key : IsIso (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) →
      (SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) ↔ IsCocartesianEdge e) from
    ⟨fun h => ⟨isIso_map_of_isEquivalenceEdge e h, (key (isIso_map_of_isEquivalenceEdge e h)).1 h⟩,
      fun h => (key h.1).2 h.2⟩
  intro _
  let p : (relativeNerve F) _⦋1⦌ := pushSimplex e.base (e.fibre 0)
  have hp := isEquivalenceEdge_pushSimplex (F := F) e.base (e.fibre 0)
  have hp₁ : (relativeNerve F).δ 1 p = (relativeNerve F).δ 1 e := by
    refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    refine congrArg ((F.obj (e.base.obj 0)).map _) ?_
    refine (congrArg (fun k => (F.obj (e.base.obj 0)).map k _) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (((F.obj (e.base.obj 0)).map_id_apply _ _).trans ?_)
    show (F.map (e.base.map (𝟙 _))).app _ (e.fibre 0) = _
    rw [e.base.map_id, F.map_id]
    rfl
  -- the edge is a vertical edge after a pushed forward one
  let x := (relativeNerve F).δ 1 e
  let a : SSet.Edge x ((relativeNerve F).δ 0 p) := SSet.Edge.mk p hp₁ rfl
  have ha : IsIso (SSet.Truncated.HomotopyCategory₂.homMk a.toTruncated) :=
    (isEquivalenceEdge_iff_isIso_homMk a).1
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' p) rfl hp)
  obtain ⟨w, hw⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    (inv (SSet.Truncated.HomotopyCategory₂.homMk a.toTruncated) ≫
      SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.mk' e).toTruncated)
  let c : SSet.Edge.CompStruct a (SSet.Edge.ofTruncated w) (SSet.Edge.mk' e) :=
    .ofTruncated (.ofHomotopyCategory₂Fac
      ((congrArg (_ ≫ ·) hw).trans (IsIso.hom_inv_id_assoc _ _)))
  let s := c.simplex
  have hb : ((relativeNerve F).δ 0 s).base = (Functor.const _).obj (e.base.obj 1) := by
    have e₂ : s.base.whiskerLeft (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
        e.base := congrArg Simplex.base c.d₂
    have e₁ : s.base.whiskerLeft (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor =
        e.base := congrArg Simplex.base c.d₁
    have key : ∀ {a₀ a₁ : I} (φ : a₀ ⟶ a₁) [IsIso φ] (b : ComposableArrows I 2),
        b.whiskerLeft (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
          ComposableArrows.mk₁ φ →
        b.whiskerLeft (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor =
          ComposableArrows.mk₁ φ →
        b.whiskerLeft (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
          (Functor.const _).obj a₁ := by
      intro a₀ a₁ φ _ b h₂ h₁
      obtain ⟨q₀, q₁, q₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective b
      obtain rfl : q₀ = a₀ := Functor.congr_obj h₂ 0
      obtain rfl : q₁ = a₁ := Functor.congr_obj h₂ 1
      obtain rfl : q₂ = q₁ := Functor.congr_obj h₁ 1
      obtain rfl : f = φ :=
        eq_of_heq (Functor.hcongr_hom h₂ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      have hg : f ≫ g = f :=
        eq_of_heq (Functor.hcongr_hom h₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      obtain rfl : g = 𝟙 _ := (cancel_epi f).1 (hg.trans (Category.comp_id f).symm)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have he : e.base = ComposableArrows.mk₁ (e.base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact key _ _ (e₂.trans he) (e₁.trans he)
  have h₂ : IsCocartesianEdge ((relativeNerve F).δ 2 s) := by
    rw [show (relativeNerve F).δ 2 s = p from c.d₂]
    exact isCocartesianEdge_pushSimplex e.base _
  have h₂' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((relativeNerve F).δ 2 s)) :=
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) c.d₂.symm hp
  have hd : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((relativeNerve F).δ 1 s)) :=
    ⟨SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) c.d₁.symm,
      SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) c.d₁⟩
  rw [hd, ← isEquivalenceEdge_triangle_left s h₂', isEquivalenceEdge_iff_isCocartesianEdge _ hb,
    isCocartesianEdge_triangle_left s h₂, show (relativeNerve F).δ 1 s = e from c.d₁]

/-- A map of diagrams which lifts equivalences with given starts at every object lifts those of
the relative nerves. -/
theorem exists_lift_mapNat_equivalence [∀ c, SSet.Quasicategory (G.obj c)] (α : F ⟶ G)
    (hα : ∀ (c : I) (x : (F.obj c) _⦋0⦌) (e : (G.obj c) _⦋1⦌),
      (G.obj c).δ 1 e = (α.app c).app _ x → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) →
        ∃ s : (F.obj c) _⦋1⦌, (F.obj c).δ 1 s = x ∧ (α.app c).app _ s = e ∧
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' s))
    (x : (relativeNerve F) _⦋0⦌) (e : (relativeNerve G) _⦋1⦌)
    (h : (relativeNerve G).δ 1 e = (mapNat α).app _ x)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e)) :
    ∃ s : (relativeNerve F) _⦋1⦌, (relativeNerve F).δ 1 s = x ∧ (mapNat α).app _ s = e ∧
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' s) := by
  obtain ⟨hi, hc⟩ := (isEquivalenceEdge_iff_isIso e).1 he
  obtain ⟨base, fibre, compat⟩ := e
  obtain ⟨xb, xf, xc⟩ := x
  obtain rfl : xb = base.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor :=
    (congrArg Simplex.base h).symm
  let v : (F.obj (base.obj 0)) _⦋0⦌ := xf 0
  let φ := base.map (homOfLE (Fin.zero_le (1 : Fin 2)))
  have hv : (α.app (base.obj 0)).app _ v = fibre 0 := by
    refine (congrFun (eq_of_heq (Simplex.ext_iff.1 h).2) 0).symm.trans ?_
    refine Eq.trans ?_ ((G.obj (base.obj 0)).map_id_apply _ (fibre 0))
    exact congrArg (fun k => (G.obj (base.obj 0)).map k (fibre 0))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hsrc : (G.obj (base.obj 1)).δ 1 (fibre 1) =
      (α.app (base.obj 1)).app _ ((F.map φ).app _ v) := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality φ) _) v).trans
      (congrArg ((G.map φ).app _) hv)).symm
    refine Eq.trans ?_ (compat 0 1 (Fin.zero_le _)).symm
    exact congrArg (fun k => (G.obj (base.obj 1)).map k (fibre 1))
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
        rfl))))
  obtain ⟨z, hz₁, hzα, hze⟩ := hα _ _ _ hsrc hc
  let f : ∀ j : Fin 2, (F.obj (base.obj j)).obj (op ⦋(j : ℕ)⦌) := fun
    | ⟨0, _⟩ => v
    | ⟨1, _⟩ => z
  have hid : ∀ j : Fin 2, (F.map (base.map (homOfLE (le_refl j)))).app _ (f j) =
      (F.obj (base.obj j)).map (initialIncl (le_refl j)).op (f j) := fun j => by
    rw [show homOfLE (le_refl j) = 𝟙 j from rfl, base.map_id, F.map_id]
    exact ((F.obj _).map_id_apply _ (f j)).symm.trans (congrArg (fun k => (F.obj _).map k (f j))
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))
  let s : Simplex F 1 :=
    { base := base
      fibre := f
      compat := fun i j hij => by
        match i, j, hij with
        | ⟨0, _⟩, ⟨0, _⟩, _ => exact hid 0
        | ⟨1, _⟩, ⟨1, _⟩, _ => exact hid 1
        | ⟨1, _⟩, ⟨0, _⟩, hij => exact (Nat.not_succ_le_zero 0 hij).elim
        | ⟨0, _⟩, ⟨1, _⟩, _ =>
          refine hz₁.symm.trans ?_
          exact congrArg (fun k => (F.obj (base.obj 1)).map k z)
            (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
              obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
              rfl)))) }
  refine ⟨s, ?_, ?_, (isEquivalenceEdge_iff_isIso (F := F) s).2 ⟨hi, ?_⟩⟩
  · refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    refine Eq.trans ?_ ((F.obj (base.obj 0)).map_id_apply _ v)
    exact congrArg (fun k => (F.obj (base.obj 0)).map k v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
    match j with
    | ⟨0, _⟩ => exact hv
    | ⟨1, _⟩ => exact hzα
  · exact hze

end Canon.RelativeNerve
