/-
Braids carry lists of bands to lists of bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BraidBands
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.FarClasp

/-!
# Braids carry lists of bands

A braid carries a product of bands to the product of the permuted bands.  Under this relation
products of braids are composites, and straight strands before or after are whiskers.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.Crosses`: a braid carries one list to another by a morphism.
* `FiniteTypeFoundations.LinkedRings.pureMap`: the morphism of a pure braid.
* `FiniteTypeFoundations.LinkedRings.lastIso`: the last band of a product.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup BraidWord)
open Canon.BraidGroup (ofWord toPerm σ natGen inclusion shift)

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {n : ℕ} {L M N : List C}

/-- The action of the braids on the morphisms from a product of bands. -/
def crossFrom (n : ℕ) (L : List C) : BraidGroup n →* Equiv.Perm (BandState n L) :=
  (crossAction n L).comp (Bridge.Braid.groupEquiv n).symm.toMonoidHom

theorem crossFrom_ofWord (v : BraidWord n) (x : BandState n L) :
    crossFrom n L (ofWord v) x = x.step (positions v) := by
  induction v generalizing x with
  | nil =>
    rw [Canon.BraidGroup.ofWord_nil, map_one]
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Category.comp_id _).symm))
  | cons c v ih =>
    obtain ⟨i, p⟩ := c
    rw [positions_cons, ← BandState.step_append, ← ih x, Canon.BraidGroup.ofWord_cons,
      map_mul, Equiv.Perm.mul_apply]
    cases p <;> simp [crossFrom, crossAction, Braid.BraidGroup.lift_σ, crossStep]

/-- The braid `x` carries the bands `L` to the bands `M` by `f`. -/
def Crosses (x : BraidGroup n) (L M : List C) (f : prodList L ⟶ prodList M) : Prop :=
  ∃ hL : L.length = n, (crossFrom n L x ⟨⟨L, 𝟙 _⟩, hL⟩).1 = ⟨M, f⟩

/-- A word carries bands as its crossings do. -/
theorem crosses_ofWord_iff {v : BraidWord n} {f : prodList L ⟶ prodList M} :
    Crosses (ofWord v) L M f ↔ L.length = n ∧ crossTo (positions v) L = ⟨M, f⟩ := by
  have e : ∀ hL : L.length = n,
      (crossFrom n L (ofWord v) ⟨⟨L, 𝟙 _⟩, hL⟩).1 = crossTo (positions v) L := fun hL => by
    rw [crossFrom_ofWord]
    exact Sigma.ext rfl (heq_of_eq (Category.id_comp _))
  exact ⟨fun ⟨hL, h⟩ => ⟨hL, (e hL).symm.trans h⟩, fun ⟨hL, h⟩ => ⟨hL, (e hL).trans h⟩⟩

theorem Crosses.length {x : BraidGroup n} {f : prodList L ⟶ prodList M} (h : Crosses x L M f) :
    L.length = n :=
  h.choose

/-- A braid carries every list of `n` bands. -/
theorem exists_crosses (x : BraidGroup n) (hL : L.length = n) :
    ∃ (M : List C) (f : prodList L ⟶ prodList M), M.length = n ∧ Crosses x L M f :=
  ⟨_, _, (crossFrom n L x ⟨⟨L, 𝟙 _⟩, hL⟩).2, hL, rfl⟩

theorem Crosses.target_eq {x : BraidGroup n} {f : prodList L ⟶ prodList M}
    {g : prodList L ⟶ prodList N} (h : Crosses x L M f) (h' : Crosses x L N g) : M = N :=
  congrArg Sigma.fst (h.choose_spec.symm.trans h'.choose_spec)

/-- Only one morphism carries. -/
theorem Crosses.unique {x : BraidGroup n} {f g : prodList L ⟶ prodList M}
    (h : Crosses x L M f) (h' : Crosses x L M g) : f = g :=
  eq_of_heq (Sigma.mk.inj (h.choose_spec.symm.trans h'.choose_spec)).2

theorem crosses_one (hL : L.length = n) : Crosses (1 : BraidGroup n) L L (𝟙 _) :=
  ⟨hL, by rw [map_one]; rfl⟩

/-- Products are composites, the left factor on top. -/
theorem Crosses.mul {x y : BraidGroup n} {f : prodList L ⟶ prodList M}
    {g : prodList M ⟶ prodList N} (hy : Crosses y L M f) (hx : Crosses x M N g) :
    Crosses (x * y) L N (f ≫ g) := by
  obtain ⟨v, rfl⟩ := Canon.BraidGroup.ofWord_surjective x
  obtain ⟨hM, hg⟩ := crosses_ofWord_iff.1 hx
  obtain ⟨hL, hf⟩ := hy
  refine ⟨hL, ?_⟩
  have hfs : crossFrom n L y ⟨⟨L, 𝟙 _⟩, hL⟩ = ⟨⟨M, f⟩, hM⟩ := Subtype.ext hf
  rw [map_mul, Equiv.Perm.mul_apply, hfs, crossFrom_ofWord]
  show (⟨(crossTo (positions v) M).1, f ≫ (crossTo (positions v) M).2⟩ :
    Σ K : List C, prodList L ⟶ prodList K) = _
  rw [hg]

/-- The inverse carries back. -/
theorem Crosses.exists_inv {x : BraidGroup n} {f : prodList L ⟶ prodList M}
    (h : Crosses x L M f) (hM : M.length = n) :
    ∃ g, Crosses x⁻¹ M L g ∧ f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨K, g, -, hg⟩ := exists_crosses x⁻¹ hM
  have h₁ := h.mul hg
  rw [inv_mul_cancel] at h₁
  obtain rfl := h₁.target_eq (crosses_one h.length)
  have h₂ := hg.mul h
  rw [mul_inv_cancel] at h₂
  exact ⟨g, hg, h₁.unique (crosses_one h.length), h₂.unique (crosses_one hM)⟩

/-- A pure braid carries each list to itself. -/
theorem exists_crosses_self {x : BraidGroup n} (hx : toPerm x = 1) (hL : L.length = n) :
    ∃ f, Crosses x L L f := by
  obtain ⟨v, rfl⟩ := Canon.BraidGroup.ofWord_surjective x
  obtain ⟨M, f, -, h⟩ := exists_crosses (ofWord v) hL
  have e : permuteBy (positions v) L = M := congrArg Sigma.fst (crosses_ofWord_iff.1 h).2
  subst hL
  have e' := permuteBy_positions v fun i : Fin L.length => L[(i : ℕ)]
  rw [hx] at e'
  simp [← Equiv.Perm.inv_def, e] at e'
  subst e'
  exact ⟨f, h⟩

open Classical in
/-- The endomorphism of a product of bands given by a pure braid; the identity otherwise. -/
def pureMap (x : BraidGroup n) (L : List C) : prodList L ⟶ prodList L :=
  if h : ∃ f, Crosses x L L f then h.choose else 𝟙 _

theorem Crosses.pureMap_eq {x : BraidGroup n} {f : prodList L ⟶ prodList L}
    (h : Crosses x L L f) : pureMap x L = f := by
  rw [pureMap, dif_pos ⟨f, h⟩]
  exact Crosses.unique (Exists.choose_spec ⟨f, h⟩) h

theorem crosses_pureMap {x : BraidGroup n} (hx : toPerm x = 1) (hL : L.length = n) :
    Crosses x L L (pureMap x L) := by
  obtain ⟨f, hf⟩ := exists_crosses_self hx hL
  rwa [hf.pureMap_eq]

theorem pureMap_mul {x y : BraidGroup n} (hx : toPerm x = 1) (hy : toPerm y = 1)
    (hL : L.length = n) : pureMap (x * y) L = pureMap y L ≫ pureMap x L :=
  ((crosses_pureMap hy hL).mul (crosses_pureMap hx hL)).pureMap_eq

theorem pureMap_one (hL : L.length = n) : pureMap (1 : BraidGroup n) L = 𝟙 _ :=
  (crosses_one hL).pureMap_eq

theorem pureMap_comp_inv {x : BraidGroup n} (hx : toPerm x = 1) (hL : L.length = n) :
    pureMap x L ≫ pureMap x⁻¹ L = 𝟙 _ ∧ pureMap x⁻¹ L ≫ pureMap x L = 𝟙 _ := by
  obtain ⟨g, hg, h₁, h₂⟩ := (crosses_pureMap hx hL).exists_inv hL
  rw [hg.pureMap_eq]
  exact ⟨h₁, h₂⟩

/-- A straight strand before is a whisker on the left. -/
theorem Crosses.cons {x : BraidGroup n} {f : prodList L ⟶ prodList M} (h : Crosses x L M f)
    (a : C) : Crosses (shift 1 (Nat.le_of_eq (Nat.add_comm 1 n)) x) (a :: L) (a :: M) (a ◁ f) := by
  obtain ⟨v, rfl⟩ := Canon.BraidGroup.ofWord_surjective x
  obtain ⟨hL, hf⟩ := crosses_ofWord_iff.1 h
  rw [← Canon.BraidGroup.ofWord_map_shift (Nat.le_of_eq (Nat.add_comm 1 n)) v
    (fun i => ⟨1 + i, by omega⟩) fun _ => rfl]
  refine crosses_ofWord_iff.2 ⟨by simp [hL], ?_⟩
  have e : positions (v.map fun l => ((⟨1 + l.1, by omega⟩ : Fin (n + 1 - 1)), l.2)) =
      (positions v).map fun c => (c.1 + 1, c.2) := by
    simp [positions, List.map_reverse, Function.comp_def, Nat.add_comm 1]
  rw [e]
  have key : ∀ (w : List (ℕ × Bool)) (L : List C), crossTo (w.map fun c => (c.1 + 1, c.2)) (a :: L)
      = ⟨a :: (crossTo w L).1, a ◁ (crossTo w L).2⟩ := by
    intro w
    induction w with
    | nil => exact fun L => Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id a _).symm)
    | cons c w ih =>
      intro L
      have := congrArg (fun y => (⟨y.1, a ◁ crossList c.2 c.1 L ≫ y.2⟩ :
        Σ K : List C, prodList (a :: L) ⟶ prodList K)) (ih (swapAt c.1 L))
      exact this.trans (Sigma.ext rfl
        (heq_of_eq (MonoidalCategory.whiskerLeft_comp a _ _).symm))
  rw [key, hf]

/-- The last band of a product. -/
def lastIso : ∀ (L : List C) (t : C), prodList (L ++ [t]) ≅ prodList L ⊗ t
  | [], t => (ρ_ t) ≪≫ (λ_ t).symm
  | a :: L, t => whiskerLeftIso a (lastIso L t) ≪≫ (α_ a (prodList L) t).symm

private theorem crossTo_last (p : Bool) : ∀ (i : ℕ) (L : List C) (t : C), i + 1 < L.length →
    (⟨swapAt i (L ++ [t]), crossList p i (L ++ [t])⟩ :
      Σ K : List C, prodList (L ++ [t]) ⟶ prodList K) = ⟨swapAt i L ++ [t], (lastIso L t).hom ≫
        crossList p i L ▷ t ≫ (lastIso (swapAt i L) t).inv⟩
  | 0, a :: b :: r, t, _ => Sigma.ext rfl (heq_of_eq (by
      show crossList p 0 (a :: b :: (r ++ [t])) =
        (a ◁ (b ◁ (lastIso r t).hom ≫ (α_ b (prodList r) t).inv) ≫ (α_ a _ t).inv) ≫
          crossList p 0 (a :: b :: r) ▷ t ≫ ((α_ b _ t).hom ≫
            b ◁ ((α_ a (prodList r) t).hom ≫ a ◁ (lastIso r t).inv))
      simp only [crossList, prodList]
      symm
      calc _ = 𝟙 _ ⊗≫ ((a ⊗ b) ◁ (lastIso r t).hom ≫ crossPair p a b ▷ (prodList r ⊗ t)) ⊗≫
            (b ⊗ a) ◁ (lastIso r t).inv ⊗≫ 𝟙 (b ⊗ (a ⊗ prodList (r ++ [t]))) := by monoidal
        _ = 𝟙 _ ⊗≫ crossPair p a b ▷ prodList (r ++ [t]) ⊗≫
            (b ⊗ a) ◁ ((lastIso r t).hom ≫ (lastIso r t).inv) ⊗≫
              𝟙 (b ⊗ (a ⊗ prodList (r ++ [t]))) := by rw [whisker_exchange]; monoidal
        _ = _ := by rw [Iso.hom_inv_id]; monoidal))
  | 0, [], _, h => absurd h (by simp)
  | 0, [_], _, h => absurd h (by simp)
  | _ + 1, [], _, h => absurd h (by simp)
  | i + 1, a :: L, t, h => by
    have := congrArg (fun y => (⟨a :: y.1, a ◁ y.2⟩ : Σ K : List C,
      prodList (a :: (L ++ [t])) ⟶ prodList K)) (crossTo_last p i L t (by simpa using h))
    refine this.trans (Sigma.ext rfl (heq_of_eq ?_))
    show a ◁ ((lastIso L t).hom ≫ crossList p i L ▷ t ≫ (lastIso (swapAt i L) t).inv) =
      (a ◁ (lastIso L t).hom ≫ (α_ a _ t).inv) ≫ (a ◁ crossList p i L) ▷ t ≫
        ((α_ a _ t).hom ≫ a ◁ (lastIso (swapAt i L) t).inv)
    monoidal

/-- A straight strand after is a whisker on the right. -/
theorem Crosses.append_last {x : BraidGroup n} {f : prodList L ⟶ prodList M}
    (h : Crosses x L M f) (t : C) : Crosses (inclusion n.le_succ x) (L ++ [t]) (M ++ [t])
      ((lastIso L t).hom ≫ f ▷ t ≫ (lastIso M t).inv) := by
  obtain ⟨v, rfl⟩ := Canon.BraidGroup.ofWord_surjective x
  obtain ⟨hL, hf⟩ := crosses_ofWord_iff.1 h
  rw [← Canon.BraidGroup.ofWord_map_inclusion n.le_succ v
    (fun i => ⟨i, by omega⟩) fun _ => rfl]
  refine crosses_ofWord_iff.2 ⟨by simp [hL], ?_⟩
  rw [show positions (v.map fun l => ((⟨(l.1 : ℕ), by omega⟩ : Fin (n + 1 - 1)), l.2)) =
    positions v by simp [positions, List.map_reverse, Function.comp_def]]
  have key : ∀ (w : List (ℕ × Bool)), (∀ c ∈ w, c.1 + 1 < n) → ∀ L : List C, L.length = n →
      crossTo w (L ++ [t]) = ⟨(crossTo w L).1 ++ [t],
        (lastIso L t).hom ≫ (crossTo w L).2 ▷ t ≫ (lastIso (crossTo w L).1 t).inv⟩ := by
    intro w
    induction w with
    | nil => exact fun _ L _ => Sigma.ext rfl (heq_of_eq (by
        show 𝟙 _ = (lastIso L t).hom ≫ 𝟙 (prodList L) ▷ t ≫ (lastIso L t).inv
        rw [id_whiskerRight, Category.id_comp, Iso.hom_inv_id]))
    | cons c w ih =>
      intro hw L hL
      have h1 := crossTo_last c.2 c.1 L t (hL.symm ▸ hw c List.mem_cons_self)
      have h2 := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd)) (swapAt c.1 L)
        ((length_swapAt _ _).trans hL)
      have a₁ : swapAt c.1 (L ++ [t]) = swapAt c.1 L ++ [t] := congrArg Sigma.fst h1
      show (⟨permuteBy w (swapAt c.1 (L ++ [t])),
        crossList c.2 c.1 (L ++ [t]) ≫ crossWord w (swapAt c.1 (L ++ [t]))⟩ :
          Σ K : List C, prodList (L ++ [t]) ⟶ prodList K) = _
      refine (congrArg (fun y => (⟨(crossTo w y.1).1, y.2 ≫ (crossTo w y.1).2⟩ :
        Σ K : List C, prodList (L ++ [t]) ⟶ prodList K)) h1).trans ?_
      simp only
      rw [h2]
      refine Sigma.ext rfl (heq_of_eq ?_)
      simp only [crossTo, crossWord, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← comp_whiskerRight_assoc]
      rfl
  rw [key _ (fun c hc => ?_) L hL, hf]
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
  have := a.1.isLt
  show (a.1 : ℕ) + 1 < n
  omega

/-- The two last bands of a product. -/
def lastTwoIso (L : List C) (a b : C) : prodList (L ++ [a] ++ [b]) ≅ prodList L ⊗ (a ⊗ b) :=
  lastIso (L ++ [a]) b ≪≫ whiskerRightIso (lastIso L a) b ≪≫ α_ _ _ _

/-- The crossing of the two last strands is their braiding. -/
theorem crosses_lastTwo : ∀ (L : List C) (a b : C),
    Crosses (natGen (L.length + 2) L.length) (L ++ [a] ++ [b]) (L ++ [b] ++ [a])
      ((lastTwoIso L a b).hom ≫ prodList L ◁ (β_ a b).hom ≫ (lastTwoIso L b a).inv)
  | [], a, b => by
    have hσ : natGen 2 0 = ofWord ([(⟨0, by omega⟩, true)] : BraidWord 2) := by
      simp [Canon.BraidGroup.natGen_of_lt]
      rfl
    show Crosses (natGen 2 0) [a, b] [b, a] _
    rw [hσ]
    refine crosses_ofWord_iff.2 ⟨rfl, Sigma.ext rfl (heq_of_eq ?_)⟩
    show crossList true 0 [a, b] ≫ 𝟙 _ = _
    show ((α_ a b (𝟙_ C)).inv ≫ (β_ a b).hom ▷ 𝟙_ C ≫ (α_ b a (𝟙_ C)).hom) ≫
        𝟙 (b ⊗ a ⊗ 𝟙_ C) =
      ((a ◁ ((ρ_ b).hom ≫ (λ_ b).inv) ≫ (α_ a (𝟙_ C) b).inv) ≫
          ((ρ_ a).hom ≫ (λ_ a).inv) ▷ b ≫ (α_ (𝟙_ C) a b).hom) ≫
        𝟙_ C ◁ (β_ a b).hom ≫ ((α_ (𝟙_ C) b a).inv ≫
          ((λ_ b).hom ≫ (ρ_ b).inv) ▷ a) ≫
            ((α_ b (𝟙_ C) a).hom ≫ b ◁ ((λ_ a).hom ≫ (ρ_ a).inv))
    monoidal
  | c :: L, a, b => by
    have h := (crosses_lastTwo L a b).cons c
    rw [Canon.BraidGroup.shift_natGen _ (show L.length < L.length + 2 - 1 by omega),
      Nat.add_comm 1] at h
    have e : c ◁ ((lastTwoIso L a b).hom ≫ prodList L ◁ (β_ a b).hom ≫ (lastTwoIso L b a).inv) =
        (lastTwoIso (c :: L) a b).hom ≫ prodList (c :: L) ◁ (β_ a b).hom ≫
          (lastTwoIso (c :: L) b a).inv := by
      simp only [lastTwoIso, lastIso, prodList, List.cons_append, Iso.trans_hom, Iso.trans_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
        Iso.symm_hom, Iso.symm_inv]
      dsimp
      monoidal
    exact e ▸ h

end FiniteTypeFoundations.LinkedRings

end
