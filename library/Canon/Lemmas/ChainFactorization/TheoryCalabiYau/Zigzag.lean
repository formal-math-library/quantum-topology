/-
The copairing of an open theory is inverse to its pairing.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.JoinCell

/-!
# The zigzag of an open theory

The disc of the copairing followed by that of the pairing, one interval shared, is a chain of
discs with two slots, hence the strip.

* `zigzag`: the law of the extended category.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The copairing, then the pairing at the first of its intervals. -/
def zigzagHom (a b : L) : (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)] :=
  discHom (.copairing b a) [(a, b)] ≫ betweenHom (.pairing a b) [] [(a, b)]

/-- The cell of the copairing beside an interval. -/
def copairingCell (a b : L) :
    CellList (openBoundary [(a, b)]) (openBoundary [(a, b), (b, a), (a, b)]) :=
  [.disc [(0, some b), (4, some a)], .openOut ⟨0, Nat.succ_pos _⟩ 4,
    .openIn ⟨0, Nat.one_pos⟩ 0, .disc [(1, some b), (3, some a)],
    .openOut ⟨1, Nat.le.step Nat.le.refl⟩ 1, .openOut ⟨2, Nat.le.refl⟩ 3]

/-- The cell of the pairing of the first two of three intervals. -/
def pairingCell (a b : L) :
    CellList (openBoundary [(a, b), (b, a), (a, b)]) (openBoundary [(a, b)]) :=
  [.disc [(0, some b), (4, some a)], .openOut ⟨0, Nat.one_pos⟩ 4, .openIn ⟨2, Nat.le.refl⟩ 0,
    .disc [(1, some b), (3, some a)], .openIn ⟨0, Nat.succ_pos _⟩ 1,
    .openIn ⟨1, Nat.le.step Nat.le.refl⟩ 3]

/-- The zigzag is one cell. -/
theorem zigzagHom_hom (a b : L) :
    (zigzagHom a b : (openObject [(a, b)] : Open K d L) ⟶ _).hom =
      chainClass K d (openGlue (copairingCell a b) (pairingCell a b)) ∧
      (openGlue (copairingCell a b) (pairingCell a b)).IsNodal := by
  have hl : (copairingCell a b).IsNodal :=
    (show ((Disc.copairing b a).cellBeside [(a, b)] :
      CellList (openBoundary [(a, b)]) (openBoundary [(a, b), (b, a), (a, b)])) =
        copairingCell a b from rfl) ▸ Disc.isNodal_cellBeside _ _
  let σ : BoundaryIso (openBoundary [(a, b), (b, a), (a, b)])
      (openBoundary [(a, b), (a, b), (b, a)]) :=
    (IntervalPerm.swapLast ([] : List (L × L)) [(a, b), (b, a)] [(a, b)]).boundaryIso
  let τ : BoundaryIso (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    (IntervalPerm.swapLast ([] : List (L × L)) [(a, b)] []).boundaryIso
  have hcb : (((Disc.pairing a b).cellBeside [(a, b)]) :
      CellList (openBoundary [(a, b), (a, b), (b, a)]) (openBoundary [(a, b)])).IsNodal :=
    Disc.isNodal_cellBeside _ _
  have hr₀ : CellList.reindex σ.symm τ ((Disc.pairing a b).cellBeside [(a, b)] :
      CellList (openBoundary [(a, b), (a, b), (b, a)]) (openBoundary [(a, b)])) =
        pairingCell a b :=
    rfl
  have hr : (pairingCell a b).IsNodal := hr₀ ▸ hcb.reindex σ.symm τ
  refine ⟨?_, IsNodal.openGlue rfl hl hr⟩
  have key : ∀ q : CellList (openBoundary [(a, b), (a, b), (b, a)]) (openBoundary [(a, b)]),
      q.IsNodal → CellList.reindex σ.symm τ q = pairingCell a b →
      glueChain K d (openBoundary [(a, b)]) (openBoundary [(a, b), (b, a), (a, b)])
        (openBoundary [(a, b)]) (chainClass K d (copairingCell a b))
        (glueChain K d (openBoundary [(a, b), (b, a), (a, b)])
          (openBoundary [(a, b), (a, b), (b, a)]) (openBoundary [(a, b)]) (surfaceRelabel K d σ)
          (glueChain K d (openBoundary [(a, b), (a, b), (b, a)]) (openBoundary [(a, b)])
            (openBoundary [(a, b)]) (chainClass K d q) (surfaceRelabel K d τ))) =
        chainClass K d (openGlue (copairingCell a b) (pairingCell a b)) := by
    intro q hq hq₀
    rw [surfaceRelabel, surfaceRelabel, glueChain_chainClass hq (isNodal_relabelling_iso τ),
      glueSum_relabelling_iso_right _ hq,
      glueChain_chainClass (isNodal_relabelling_iso σ) (hq.reindex _ _),
      glueSum_relabelling_iso_left _ (hq.reindex _ _), reindex_reindex, BoundaryIso.refl_trans,
      BoundaryIso.trans_refl, hq₀, glueChain_chainClass hl hr, glueSum_eq_chainClass K d rfl]
  exact key _ hcb hr₀

/-- **The zigzag is the strip.** -/
theorem zigzagHom_eq_id (a b : L) :
    (zigzagHom a b : (openObject [(a, b)] : Open K d L) ⟶ _) = 𝟙 _ := by
  obtain ⟨hz, hs⟩ := zigzagHom_hom (K := K) (d := d) a b
  refine InducedCategory.hom_ext (hz.trans ?_)
  let X : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(1, some b), (9, some a)], .openOut ⟨0, Nat.one_pos⟩ 9,
      .disc [(3, some b), (7, some a)]]
  let D : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(2, some b), (6, some a)], .edge 7 2, .edge 1 6]
  have hg : openGlue (copairingCell a b) (pairingCell a b) =
      X ++ .disc ([(0, some b)] ++ [(8, some a)]) :: .edge 3 8 ::
        .openIn ⟨0, Nat.one_pos⟩ 0 :: D :=
    rfl
  rw [hg] at hs ⊢
  -- the strip of the incoming interval
  have h₁ := hs.rotate_append (u := [(0, some b)]) (v := [(8, some a)])
  have rel₁ := CellRelation.absorbBivalent (d := d) X
    (.openIn ⟨0, Nat.one_pos⟩ 0 :: D) 8 0 3 (some a) (some b) (by decide)
  refine ((chainClass_rotate_small (K := K) (d := d) X _ (u := [(0, some b)])
    (v := [(8, some a)]) (by simp)).trans (chainClass_eq_of_relation K d h₁ rel₁)).trans ?_
  rw [Int.cast_one, chains_one_smul]
  have h₂ := rel₁.isNodal h₁ one_ne_zero
  -- the disc of the copairing
  let Y : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    X ++ [.openIn ⟨0, Nat.one_pos⟩ 3]
  have hY : (X ++ .openIn ⟨0, Nat.one_pos⟩ 0 :: D).map
      (CellItem.mapEnds fun x => if x = 0 then 3 else x) =
      Y ++ .disc [(2, some b), (6, some a)] :: .edge 7 2 :: [.edge 1 6] :=
    rfl
  rw [hY] at h₂ ⊢
  have rel₂ := CellRelation.absorbBivalent (d := d) Y [.edge 1 6] 2 6 7 (some b) (some a)
    (by decide)
  refine (chainClass_eq_of_relation K d h₂ rel₂).trans ?_
  rw [Int.cast_one, chains_one_smul]
  have h₃ := rel₂.isNodal h₂ one_ne_zero
  -- the disc of the pairing
  let Z : CellList (openBoundary [(a, b)]) (openBoundary [(a, b)]) :=
    [.disc [(1, some b), (9, some a)], .openOut ⟨0, Nat.one_pos⟩ 9]
  have hZ : (Y ++ [CellItem.edge 1 6]).map (CellItem.mapEnds fun x => if x = 6 then 7 else x) =
      (Z ++ [.disc ([(3, some b)] ++ [(7, some a)])]) ++
        ([CellItem.openIn ⟨0, Nat.one_pos⟩ 3] ++ ([CellItem.edge 1 7] ++ [])) :=
    rfl
  rw [hZ] at h₃ ⊢
  have h₄ : IsNodal (Z ++ .disc ([(3, some b)] ++ [(7, some a)]) :: .edge 1 7 ::
      [.openIn ⟨0, Nat.one_pos⟩ 3]) :=
    h₃.of_perm (List.Perm.append_left (Z ++ [.disc ([(3, some b)] ++ [(7, some a)])])
      (List.Perm.swap _ _ []) |>.trans (List.Perm.of_eq (List.append_assoc Z _ _)))
  have h₅ := h₄.rotate_append (u := [(3, some b)]) (v := [(7, some a)])
  have rel₃ := CellRelation.absorbBivalent (d := d) Z
    [.openIn ⟨0, Nat.one_pos⟩ 3] 7 3 1 (some a) (some b) (by decide)
  refine (chainClass_move_block (K := K) (d := d) _ _ _ [] (by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])).trans ?_
  refine (congrArg (chainClass K d) (List.append_assoc Z _ _)).trans ?_
  refine ((chainClass_rotate_small (K := K) (d := d) Z
    [.edge 1 7, .openIn ⟨0, Nat.one_pos⟩ 3] (u := [(3, some b)])
    (v := [(7, some a)]) (by simp)).trans (chainClass_eq_of_relation K d h₅ rel₃)).trans ?_
  rw [Int.cast_one, chains_one_smul]
  refine (chainClass_map_mapSlots (Equiv.swap 0 1 * Equiv.swap 2 9) _).symm.trans ?_
  exact congrArg (chainClass K d) rfl

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- Discs between equal sequences agree. -/
theorem betweenHom_ofEq (g : Disc L) {α β R : List (L × L)} (h : α = β) :
    (betweenHom g β R : (openObject ((β ++ g.source) ++ R) : Open K d L) ⟶ _) =
      permHom (IntervalPerm.ofEq (congrArg (fun γ => (γ ++ g.source) ++ R) h.symm)) ≫
        betweenHom g α R ≫
          permHom (IntervalPerm.ofEq (congrArg (fun γ => (γ ++ g.target) ++ R) h)) := by
  subst h
  have e : ∀ {δ : List (L × L)} (p : δ = δ),
      (permHom (IntervalPerm.ofEq p) : (openObject δ : Open K d L) ⟶ _) = 𝟙 _ := fun p => by
    rw [show IntervalPerm.ofEq p = IntervalPerm.refl _ from IntervalPerm.ext_pos fun _ => rfl,
      permHom_refl]
  simp only [e, Category.id_comp, Category.comp_id]

/-- The zigzag beside further intervals is the strip. -/
theorem zigzagHom_beside (a b : L) (α : List (L × L)) :
    permHom (IntervalPerm.ofEq (List.append_nil (α ++ [(a, b)])).symm) ≫
      discHom (.copairing b a) (α ++ [(a, b)]) ≫
        permHom (IntervalPerm.ofEq (show (α ++ [(a, b)]) ++ [(b, a), (a, b)] =
          (α ++ [(a, b), (b, a)]) ++ [(a, b)] by simp)) ≫
            betweenHom (.pairing a b) α [(a, b)] ≫
              permHom (IntervalPerm.ofEq (show (α ++ []) ++ [(a, b)] = α ++ [(a, b)] by
                rw [List.append_nil])) = 𝟙 (openObject (α ++ [(a, b)]) : Open K d L) := by
  let g : Disc L := .copairing b a
  let h : Disc L := .pairing a b
  let e₀ : α ++ [(a, b)] = (α ++ [(a, b)]) ++ g.source := (List.append_nil _).symm
  refine eq_of_appendHom ?_
  rw [Category.comp_id]
  refine Eq.trans ?_ ((congrArg (· ≫ appendHom α [(a, b)])
    ((congrArg (tensorHom (𝟙 (openObject α : Open K d L))) (zigzagHom_eq_id a b)).trans
      (tensorHom_id _ _))).trans (Category.id_comp _))
  let A := discHom (K := K) (d := d) g [(a, b)]
  let B := betweenHom (K := K) (d := d) h [] [(a, b)]
  have hA : tensorHom (𝟙 (openObject α : Open K d L)) A ≫ appendHom α ([(a, b)] ++ g.target) =
      appendHom α ([(a, b)] ++ g.source) ≫
        permHom (IntervalPerm.ofEq (List.append_assoc α [(a, b)] g.source).symm) ≫
          discHom g (α ++ [(a, b)]) ≫
            permHom (IntervalPerm.ofEq (List.append_assoc α [(a, b)] g.target)) :=
    (tensorHom_discHom g α [(a, b)]).trans (Category.assoc _ _ _)
  have hB := tensorHom_betweenHom (K := K) (d := d) h α [] [(a, b)]
  refine Eq.trans ?_ (congrArg (· ≫ appendHom α [(a, b)])
    (tensorHom_id_comp (X := openObject α) A B))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (tensorHom (𝟙 (openObject α : Open K d L)) A ≫ ·) hB).symm
  rw [betweenHom_ofEq h (List.append_nil α).symm]
  simp only [Category.assoc, permHom_comp_assoc]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hA).symm
  have assoc₄ : ∀ {A B C D E F : Open K d L} (f : A ⟶ B) (p : B ⟶ C) (q : C ⟶ D) (r : D ⟶ E)
      (t : E ⟶ F), (f ≫ p ≫ q ≫ r) ≫ t = f ≫ p ≫ q ≫ r ≫ t := by
    intros
    simp only [Category.assoc]
  refine Eq.trans ?_ (assoc₄ _ _ _ _ _).symm
  refine congrArg (appendHom α [(a, b)] ≫ ·) (congrArg (permHom (IntervalPerm.ofEq e₀) ≫ ·)
    (congrArg (discHom g (α ++ [(a, b)]) ≫ ·) ?_))
  refine Eq.trans ?_ (permHom_comp_assoc _ _ _).symm
  refine congrArg₂ (· ≫ ·) (congrArg _ (IntervalPerm.ext_pos fun _ => rfl))
    (congrArg (betweenHom h α [(a, b)] ≫ ·) ?_)
  refine Eq.trans ?_ (permHom_comp _ _).symm
  exact congrArg _ (IntervalPerm.ext_pos fun _ => rfl)

/-- The copairing followed by the pairing is the identity. -/
theorem zigzag (hM : IsHSplit M) (a b : L) (α : List (L × L))
    (x : M.obj (openObject (α ++ [(a, b)]))) :
    permMap M (IntervalPerm.ofEq (show (α ++ []) ++ [(a, b)] = α ++ [(a, b)] by
        rw [List.append_nil]))
      ((intervalFunctor M hM).actBetween (discMap M) (.pairing a b) α [(a, b)]
        (permMap M (IntervalPerm.ofEq (show (α ++ [(a, b)]) ++ [(b, a), (a, b)] =
            (α ++ [(a, b), (b, a)]) ++ [(a, b)] by simp))
          (discMap M (.copairing b a) (α ++ [(a, b)])
            (permMap M (IntervalPerm.ofEq (List.append_nil (α ++ [(a, b)])).symm) x)))) = x := by
  let g : Disc L := .copairing b a
  let h : Disc L := .pairing a b
  show permMap M (IntervalPerm.ofEq (show (α ++ h.target) ++ [(a, b)] = α ++ [(a, b)] by
      simp [h, Disc.target])) ((intervalFunctor M hM).actBetween (discMap M) h α [(a, b)]
    (permMap M (IntervalPerm.ofEq (show (α ++ [(a, b)]) ++ g.target = (α ++ h.source) ++ [(a, b)] by
      simp [g, h, Disc.target, Disc.source])) (discMap M g (α ++ [(a, b)])
        (permMap M (IntervalPerm.ofEq (show α ++ [(a, b)] = (α ++ [(a, b)]) ++ g.source from
          (List.append_nil _).symm)) x)))) = x
  rw [actBetween_apply, discMap_apply, show (g.weight : K) = 1 from Int.cast_one,
    show (h.weight : K) = 1 from Int.cast_one]
  simp only [one_smul, ← M.act_comp, Category.assoc]
  exact (congrArg (fun φ => M.act φ x) (zigzagHom_beside a b α)).trans (M.act_id x)

end ChainFactorization.TheoryCalabiYau
