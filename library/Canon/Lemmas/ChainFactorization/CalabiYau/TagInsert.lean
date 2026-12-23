/-
Emissions feeding absorptions on named intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.DiscUnit
import Canon.Lemmas.ChainFactorization.CalabiYau.Zigzag

/-!
# An emission absorbed at once

A disc without inputs whose outputs an absorption takes in gives the absorption by the composite
operator.  A disc with one slot next to a copairing thereby emits the unit.

## Main results

* `phaseMap_insertBefore`: the composite of an emission and an absorption.
* `phaseMap_copairing_one`: a copairing and a disc with one slot emit the unit.
-/

universe w u v t

namespace ChainFactorization.UnitalExtendedCalabiYau

open IntervalFunctor Emitter Absorber

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ}

/-- A phase map of one absorption alone. -/
theorem phaseMap_absorber (f : Absorber Φ lab) {S : List ι} (hN : (S ++ f.tags).Nodup)
    (x : Φ.obj ((S ++ f.tags).map lab)) : phaseMap [] [f] (S ++ f.tags) S x = f.app S x := by
  show f.app S (Φ.relabel lab ((S ++ f.tags) ++ []) (S ++ f.tags)
    (Φ.relabel lab (S ++ (f.tags ++ [])) ((S ++ f.tags) ++ [])
      (Φ.relabel lab ((S ++ f.tags) ++ []) (S ++ (f.tags ++ []))
        (Φ.relabel lab (S ++ f.tags) ((S ++ f.tags) ++ []) x)))) = _
  rw [Φ.relabel_trans (by simp), Φ.relabel_trans (by simp), Φ.relabel_trans (by simp),
    Φ.relabel_refl hN]

/-- An emission absorbed at once is an absorption by the composite operator. -/
theorem phaseMap_insertBefore {g : Disc Λ} (hg : g.source = []) {A : List (Λ × Λ)} {q : ℤ}
    (f : Φ.Operator (g.target ++ A) [] q) {B T : List ι} (hB : B.map lab = g.target)
    (hT : T.map lab = A) {U V : List ι} (hp : (U ++ B).Perm (V ++ (B ++ T)))
    (hN : (U ++ B).Nodup) (x : Φ.obj (U.map lab)) :
    phaseMap [Emitter.ofDisc g hg B hB]
        [Absorber.ofOperator f (B ++ T) (by rw [List.map_append, hB, hT])] U V x =
      phaseMap [] [Absorber.ofOperator ((Φ.insertBefore g hg A).comp f) T hT] U V x := by
  classical
  have hU : U.Perm (V ++ T) := List.perm_iff_count.2 fun t => by
    have h := hp.count_eq t
    simp only [List.count_append] at h ⊢
    omega
  have hS : ((V ++ T) ++ B).Nodup := (hU.append_right B).nodup_iff.1 hN
  have hswap : ((V ++ T) ++ B).Perm ((V ++ B) ++ T) := by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left V
  have hx : Φ.relabel lab (V ++ T) U (Φ.relabel lab U (V ++ T) x) = x := by
    rw [Φ.relabel_trans hU, Φ.relabel_refl hN.of_append_left]
  have hV : V.Nodup := hS.of_append_left.of_append_left
  generalize Φ.relabel lab U (V ++ T) x = y at hx
  subst hx
  rw [phaseMap_relabel hU.symm (List.Perm.refl V)
      (show ((V ++ T) ++ ([] ++ B)).Perm (V ++ ((B ++ T) ++ [])) by simpa using hswap)
      (by simpa [Emitter.ofDisc] using hS),
    phaseMap_relabel hU.symm (List.Perm.refl V)
      (show ((V ++ T) ++ []).Perm (V ++ (T ++ [])) by simp) (by simpa using hS.of_append_left)]
  erw [Φ.relabel_refl hV, Φ.relabel_refl hV]
  erw [phaseMap_single _ _ (show ((V ++ T) ++ B).Perm (V ++ (B ++ T)) by simpa using hswap) hS,
    phaseMap_absorber (Absorber.ofOperator ((Φ.insertBefore g hg A).comp f) T hT)
      hS.of_append_left, Emitter.ofDisc_app hg B hB hS.of_append_left]
  show (Absorber.ofOperator f (B ++ T) _).app V
    (Φ.relabel lab ((V ++ T) ++ B) (V ++ (B ++ T)) _) = _
  rw [← Φ.relabel_trans hswap, Φ.relabel_eq_ofEq (List.append_assoc V B T)
    (hswap.nodup_iff.1 hS), Φ.relabel_swapLast hS]
  subst hT
  have gen : ∀ (γ tt σ : List (Λ × Λ)) (f' : Φ.Operator (tt ++ T.map lab) [] q)
      (c : Φ.Operator σ tt (g.deg dim)) (_ : γ = V.map lab ++ T.map lab) (hσ : σ = [])
      (ht : tt = B.map lab) (h₁ : (V ++ T).map lab = γ ++ σ)
      (h₂ : γ ++ tt = ((V ++ T) ++ B).map lab)
      (h₃ : ((V ++ T) ++ B).map lab = (V.map lab ++ T.map lab) ++ B.map lab)
      (h₄ : (V.map lab ++ B.map lab) ++ T.map lab = ((V ++ B) ++ T).map lab)
      (h₅ : ((V ++ B) ++ T).map lab = (V ++ (B ++ T)).map lab)
      (h₆ : (V ++ (B ++ T)).map lab = V.map lab ++ (tt ++ T.map lab))
      (h₇ : (V ++ T).map lab = V.map lab ++ T.map lab) (h₈ : T.map lab = σ ++ T.map lab),
      Φ.perm (IntervalPerm.ofEq (List.append_nil (V.map lab))) (f'.app (V.map lab)
        (Φ.perm (IntervalPerm.ofEq h₆) (Φ.perm (IntervalPerm.ofEq h₅) (Φ.perm (IntervalPerm.ofEq h₄)
          (Φ.perm (IntervalPerm.swapLast (V.map lab) (T.map lab) (B.map lab))
            (Φ.perm (IntervalPerm.ofEq h₃) (Φ.perm (IntervalPerm.ofEq h₂)
              (c.app γ (Φ.perm (IntervalPerm.ofEq h₁) y))))))))) =
      Φ.perm (IntervalPerm.ofEq (List.append_nil (V.map lab)))
        ((((c.whisker (T.map lab)).precomp (IntervalPerm.ofEq h₈)).comp f').app (V.map lab)
          (Φ.perm (IntervalPerm.ofEq h₇) y)) := by
    rintro _ _ _ f' c rfl rfl rfl h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    simp only [Operator.comp, Operator.whisker, Operator.precomp, Operator.between,
      LinearMap.comp_apply, ← Φ.perm_trans]
    refine congrArg _ (congrArg _ ?_)
    refine c.app_congr (IntervalPerm.refl _) ?_ ?_ y <;>
      (refine IntervalPerm.ext_val fun i => ?_
       have := i.isLt
       simp only [List.length_append, List.length_map] at this
       simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
         IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply, List.length_append,
         List.length_map, List.length_nil]
       (repeat' split_ifs) <;> omega)
  exact gen _ _ _ f (Φ.discOperator g) List.map_append hg hB.symm _ _ _ _ _ _ _ _

/-- A copairing and a disc with one slot at its first output emit the unit at the second. -/
theorem phaseMap_copairing_one {p : Λ} {u v : ι} (hu : lab u = (p, p)) (hv : lab v = (p, p))
    {n : ℤ} (e : ((([p] : List Λ).length - 3 : ℕ) : ℤ) + dim = n) {S T : List ι}
    (h : (S ++ [u, v]).Perm (T ++ [u])) (hN : (S ++ [u, v]).Nodup) (x : Φ.obj (S.map lab)) :
    phaseMap [Emitter.ofDisc (Φ := Φ) (.copairing p p) rfl [u, v]
        (by simp [Disc.target, hu, hv])]
        [Absorber.ofOperator ((Φ.discFunctional [p] (List.cons_ne_nil _ _)).castDeg e) [u]
          (by simp [closedArcs, arcs, hu])] S T x =
      phaseMap [Emitter.ofDisc (Φ := Φ) (.unit p) rfl [v] (by simp [Disc.target, hv])] []
        S T x := by
  classical
  have hT : (S ++ [v]).Perm T := List.perm_iff_count.2 fun t => by
    have h' := h.count_eq t
    simp only [List.count_append, List.count_cons, List.count_nil] at h' ⊢
    omega
  have hp : (S ++ [u, v]).Perm ((S ++ [v]) ++ [u]) := h.trans (hT.symm.append_right _)
  have hM : ((S ++ [v]) ++ [u]).Nodup := hp.nodup_iff.1 hN
  have hx : Φ.relabel lab S S x = x := Φ.relabel_refl hN.of_append_left x
  rw [← hx, phaseMap_relabel (List.Perm.refl S) hT
      (show (S ++ ([] ++ [u, v])).Perm ((S ++ [v]) ++ ([u] ++ [])) by simpa using hp)
      (by simpa [Emitter.ofDisc] using hN),
    phaseMap_relabel (List.Perm.refl S) hT
      (show (S ++ ([] ++ [v])).Perm ((S ++ [v]) ++ []) by simp)
      (by simpa [Emitter.ofDisc] using hM.of_append_left)]
  refine congrArg _ ?_
  have hσ : ((IntervalPerm.ofEq List.map_append).trans
      (((IntervalPerm.refl (S.map lab)).append
          (((IntervalPerm.ofEq (show [u, v].map lab = [u].map lab ++ [v].map lab from rfl)).trans
            (IntervalPerm.swap ([u].map lab) ([v].map lab))).trans
          (IntervalPerm.ofEq (show [v].map lab ++ [u].map lab = [v, u].map lab from rfl)))).trans
        (IntervalPerm.ofEq List.map_append.symm)) :
      IntervalPerm ((S ++ [u, v]).map lab) ((S ++ [v, u]).map lab)).KeepsTags lab :=
    IntervalPerm.keepsTags_refl.append (IntervalPerm.keepsTags_swap [u] [v])
  have hq : (S ++ [u, v]).Perm (S ++ [v, u]) := (List.Perm.swap v u []).append_left S
  rw [phaseMap_single _ _ hp hN]
  show _ = absorb [] (S ++ [v]) (Φ.relabel lab (S ++ ([] ++ [v])) ((S ++ [v]) ++ [])
    (emit [Emitter.ofDisc (Φ := Φ) (.unit p) rfl [v] (by simp [Disc.target, hv])] S x))
  erw [emit_single _ hM.of_append_left]
  show _ = Φ.relabel lab ((S ++ [v]) ++ []) (S ++ [v]) (Φ.relabel lab _ _ _)
  erw [Φ.relabel_trans (by simp), Φ.relabel_refl hM.of_append_left,
    Emitter.ofDisc_app _ _ _ hN.of_append_left, Emitter.ofDisc_app _ _ _ hN.of_append_left]
  show (Absorber.ofOperator _ [u] _).app (S ++ [v])
    (Φ.relabel lab (S ++ [u, v]) ((S ++ [v]) ++ [u]) _) = _
  have e₁ : Φ.relabel lab (S ++ [v, u]) ((S ++ [v]) ++ [u]) =
      Φ.perm (IntervalPerm.ofEq (congrArg (List.map lab) (List.append_assoc S [v] [u]).symm)) :=
    Φ.relabel_eq_ofEq (List.append_assoc S [v] [u]).symm (hq.nodup_iff.1 hN)
  rw [← Φ.relabel_trans hq, e₁, Φ.relabel_eq_perm hq hN hσ]
  have gen : ∀ (α a b γ Y₁ Y₂ : List (Λ × Λ)) (_ : a = [(p, p)]) (_ : b = [(p, p)])
      (_ : γ = α ++ b) (x₀ : Φ.obj α) (h₁ : α = α ++ [])
      (h₂ : α ++ [(p, p), (p, p)] = α ++ (a ++ b)) (h₃ : α ++ (b ++ a) = Y₁)
      (h₄ : Y₁ = Y₂) (h₅ : Y₂ = γ ++ [(p, p)]) (h₆ : α ++ [(p, p)] = γ),
      Φ.perm (IntervalPerm.ofEq (List.append_nil γ))
          ((Φ.discFunctional [p] (List.cons_ne_nil _ _)).app γ (Φ.perm (IntervalPerm.ofEq h₅)
            (Φ.perm (IntervalPerm.ofEq h₄) (Φ.perm (IntervalPerm.ofEq h₃)
              (Φ.perm ((IntervalPerm.refl α).append (IntervalPerm.swap a b))
                (Φ.perm (IntervalPerm.ofEq h₂) ((Φ.copairingOperator p p).app α
                  (Φ.perm (IntervalPerm.ofEq h₁) x₀)))))))) =
        Φ.perm (IntervalPerm.ofEq h₆)
          ((Φ.discOperator (.unit p)).app α (Φ.perm (IntervalPerm.ofEq h₁) x₀)) := by
    rintro α _ _ _ Y₁ Y₂ rfl rfl rfl x₀ h₁ h₂ h₃ h₄ h₅ h₆
    simp only [← Φ.perm_trans]
    erw [copairing_discFunctional_one Φ p α _ ?_ _]
    · exact (Φ.perm_ofEq_self _ _).symm
    · intro i
      have := i.isLt
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_append,
        IntervalPerm.val_swap, IntervalPerm.refl, Equiv.refl_apply,
        List.length_cons, List.length_nil]
      (repeat' split_ifs) <;> omega
  have gen' := gen (S.map lab) ([u].map lab) ([v].map lab) ((S ++ [v]).map lab) _ _ (by simp [hu])
    (by simp [hv]) List.map_append x (List.append_nil _).symm (by simp [hu, hv])
    (show S.map lab ++ ([v].map lab ++ [u].map lab) = (S ++ [v, u]).map lab by simp)
    (show (S ++ [v, u]).map lab = ((S ++ [v]) ++ [u]).map lab by simp) (by simp [hu])
    (by simp [hv])
  simp only [← Φ.perm_trans] at gen'
  show Φ.perm _ ((Φ.discFunctional [p] (List.cons_ne_nil _ _)).app ((S ++ [v]).map lab)
    (Φ.perm _ (Φ.perm _ (Φ.perm _ (Φ.perm _
    (Φ.act (.copairing p p) (S.map lab) (Φ.perm _ x))))))) = _
  simp only [← Φ.perm_trans]
  exact gen'

end ChainFactorization.UnitalExtendedCalabiYau
