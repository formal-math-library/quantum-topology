import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakePerfect

/-!
# Snakes invertible up to isomorphisms in the middle

If each snake of a pairing becomes invertible when some product of invertible endomorphisms is
put in its middle, then both snakes are invertible.

## Main results

* `HigherCat.PointedMorita.SquareData.Pairing.isIso_snakes_of_middle`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareData.Pairing

variable {C : SquareData.{u}} {n : ℕ} (D : Pairing C n)

/-- An endomorphism of the second chain after the first output of `T` comes after the second
snake. -/
theorem snake'_comp_tenM_one (r : C.Mor n) (rs : C.src r = D.Y) (rt : C.tgt r = D.Y) :
    (D.withT (C.comp D.T (C.tenM r (C.one D.X))
        (by rw [D.tgt_T, C.src_tenM, rs, C.src_one]))
      (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, rt, C.tgt_one])).snake' =
      C.comp D.snake' r (by rw [D.tgt_snake', rs]) := by
  unfold snake' withT
  simp only
  rw [C.comp_congr (C.comp_tenM_one _ _ _ _) rfl, C.assoc _ _ _ _
      (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, rt, D.src_S, C.ten_assoc]),
    C.assoc _ _ _ _ (by simp only [C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit, rs])]
  refine C.comp_congr rfl ?_ _
  have h₁ : ∀ g, C.comp (C.tenM (C.tenM r (C.one D.X)) (C.one D.Y))
      (C.tenM (C.one D.Y) D.S) g = C.tenM r D.S := fun g => by
    refine (C.comp_congr ?_ (by rw [rt]) _).trans (C.tenM_eq_first r D.S).symm
    rw [C.tenM_assoc, C.tenM_one, D.src_S]
  rw [h₁]
  refine (C.tenM_eq_second r D.S).trans (C.comp_congr (by rw [rs]) ?_ _)
  rw [D.tgt_S, C.tenM_unit]

/-- Both snakes are invertible when each is after putting invertible endomorphisms in its
middle. -/
theorem isIso_snakes_of_middle {a b c a' b' c' : C.Mor n} (ha : C.IsIso a) (hb : C.IsIso b)
    (hc : C.IsIso c) (ha' : C.IsIso a') (hb' : C.IsIso b') (hc' : C.IsIso c')
    (as : C.src a = D.X) (at₀ : C.tgt a = D.X) (bs : C.src b = D.Y) (bt : C.tgt b = D.Y)
    (cs : C.src c = D.X) (ct : C.tgt c = D.X)
    (as' : C.src a' = D.X) (at' : C.tgt a' = D.X) (bs' : C.src b' = D.Y) (bt' : C.tgt b' = D.Y)
    (cs' : C.src c' = D.Y) (ct' : C.tgt c' = D.Y)
    (h : ∀ g g', C.IsIso (C.comp (C.comp (C.tenM (C.one D.X) D.T)
      (C.tenM a (C.tenM b c)) g) (C.tenM D.S (C.one D.X)) g'))
    (h' : ∀ g g', C.IsIso (C.comp (C.comp (C.tenM D.T (C.one D.Y))
      (C.tenM (C.tenM b' a') c') g) (C.tenM (C.one D.Y) D.S) g')) :
    C.IsIso D.snake ∧ C.IsIso D.snake' := by
  -- the two moved arrows out of the unit
  let T₁ := C.comp D.T (C.tenM b c) (by rw [D.tgt_T, C.src_tenM, bs, cs])
  let T₂ := C.comp D.T (C.tenM b' a') (by rw [D.tgt_T, C.src_tenM, bs', as'])
  let D₁ := D.withT T₁ (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, bt, ct])
  let D₂ := D.withT T₂ (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, bt', at'])
  have k₁ : C.IsIso D₁.snake := by
    refine ha.of_comp_left (h := by rw [at₀, D₁.src_snake]; rfl) ?_
    have e : ∀ g, C.comp (C.tenM (C.one D.X) D.T) (C.tenM a (C.tenM b c)) g =
        C.comp a (C.tenM (C.one D.X) T₁)
          (by rw [at₀, C.src_tenM, C.src_one, C.src_comp, D.src_T, C.ten_unit]) := fun g => by
      rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, as]) (by rw [D.tgt_T, C.src_tenM, bs, cs]),
        C.one_comp', C.tenM_eq_first]
      exact C.comp_congr (by rw [C.src_comp, D.src_T, C.tenM_unit]) (by rw [at₀]) _
    refine Eq.mp (congrArg C.IsIso ?_) (h (by
      simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, D.tgt_T, as, bs, cs]) (by
      simp only [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.src_one, at₀, bt, ct, D.src_S,
        C.ten_assoc]))
    rw [C.comp_congr (e _) rfl]
    exact C.assoc _ _ _ _ _
  have k₂ : C.IsIso D₂.snake' := by
    refine hc'.of_comp_left (h := by rw [ct', D₂.src_snake']; rfl) ?_
    have e : ∀ g, C.comp (C.tenM D.T (C.one D.Y)) (C.tenM (C.tenM b' a') c') g =
        C.comp c' (C.tenM T₂ (C.one D.Y))
          (by rw [ct', C.src_tenM, C.src_one, C.src_comp, D.src_T, C.unit_ten]) := fun g => by
      rw [← C.tenM_comp _ _ _ _ (by rw [D.tgt_T, C.src_tenM, bs', as'])
        (by rw [C.tgt_one, cs']), C.one_comp', C.tenM_eq_second]
      exact C.comp_congr (by rw [C.src_comp, D.src_T, C.unit_tenM]) (by rw [ct']) _
    refine Eq.mp (congrArg C.IsIso ?_) (h' (by
      simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, D.tgt_T, bs', as', cs']) (by
      simp only [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.src_one, bt', at', ct', D.src_S,
        C.ten_assoc]))
    rw [C.comp_congr (e _) rfl]
    exact C.assoc _ _ _ _ _
  -- an arrow with the first snake of `T₁` and the second of `T₂`
  obtain ⟨c₁, hcc, c₁t, hc₁, ec, -⟩ := hc.exists_inv
  obtain ⟨b₁, hbb, b₁t, hb₁, eb, -⟩ := hb.exists_inv
  have c₁s : C.src c₁ = D.X := hcc.symm.trans ct
  have b₁s : C.src b₁ = D.Y := hbb.symm.trans bt
  rw [cs] at c₁t ec
  rw [bs] at b₁t eb
  have kw : C.tgt c₁ = C.src a' := c₁t.trans as'.symm
  let D₃ := D₁.slideT (C.comp c₁ a' kw) ((C.src_comp _ _ _).trans c₁s)
    ((C.tgt_comp _ _ _).trans at')
  have k₃ : C.IsIso D₃.snake := by
    rw [D₁.snake_slideT]
    exact k₁.comp (hc₁.comp ha' kw) _
  have eT₃ : D₃.T = C.comp D.T (C.tenM b a') (by rw [D.tgt_T, C.src_tenM, bs, as']) := by
    change C.comp (C.comp D.T (C.tenM b c) _) (C.tenM (C.one D.Y) (C.comp c₁ a' kw)) _ = _
    rw [C.assoc _ _ _ _ (by simp only [C.tgt_tenM, C.src_tenM, C.src_one, C.src_comp, bt, ct,
      c₁s])]
    refine C.comp_congr rfl ?_ _
    rw [← C.tenM_comp _ _ _ _ (by rw [bt, C.src_one]) (by rw [ct, C.src_comp, c₁s]), C.comp_one',
      ← C.assoc _ _ _ hcc kw, C.comp_congr ec rfl, C.one_comp']
  have kr : C.tgt b₁ = C.src b' := b₁t.trans bs'.symm
  let r := C.comp b₁ b' kr
  have rs : C.src r = D.Y := (C.src_comp _ _ _).trans b₁s
  have rt : C.tgt r = D.Y := (C.tgt_comp _ _ _).trans bt'
  have k₃' : C.IsIso D₃.snake' := by
    refine (hb₁.comp hb' kr).of_comp_right (h := by rw [D₃.tgt_snake', C.src_comp, b₁s]; rfl) ?_
    rw [← D₃.snake'_comp_tenM_one r rs rt]
    refine Eq.mpr (congrArg C.IsIso (congrArg Pairing.snake' ?_)) k₂
    unfold withT
    congr 1
    rw [C.comp_congr eT₃ rfl, C.assoc _ _ _ _ (by
      simp only [C.tgt_tenM, C.src_tenM, C.src_one, bt, at', rs]; rfl)]
    refine C.comp_congr rfl ?_ _
    change C.comp (C.tenM b a') (C.tenM r (C.one D.X)) _ = _
    rw [← C.tenM_comp _ _ _ _ (bt.trans rs.symm) (at'.trans (C.src_one _).symm), C.comp_one',
      ← C.assoc _ _ _ hbb kr, C.comp_congr eb rfl, C.one_comp']
  -- and the given one follows it
  obtain ⟨a₁, haa, a₁t, ha₁, ea, -⟩ := ha'.exists_inv
  have a₁s : C.src a₁ = D.X := haa.symm.trans at'
  rw [as'] at a₁t ea
  exact D₃.isIso_snakes_comp_tenM k₃ k₃' hb₁ b₁s b₁t ha₁ a₁s a₁t D.T D.src_T D.tgt_T (by
    rw [C.comp_congr eT₃ rfl, C.assoc _ _ _ _ (by
      rw [C.tgt_tenM, C.src_tenM, bt, at', b₁s, a₁s])]
    refine Eq.symm ((C.comp_congr rfl ?_ _).trans (C.comp_one' (x := C.ten D.Y D.X)
      (by rw [D.tgt_T, C.src_one])))
    rw [← C.tenM_comp _ _ _ _ hbb haa, eb, ea, C.tenM_one])

end HigherCat.PointedMorita.SquareData.Pairing
