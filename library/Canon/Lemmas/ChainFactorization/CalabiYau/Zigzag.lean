/-
The zigzag identity and the symmetry of the copairing on named intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.TagOperator

/-!
# Pairing and copairing on named intervals

On named intervals a pairing next to a copairing renames one interval, the pairing is symmetric
and, as a consequence, exchanging the outputs of the copairing costs `(-1)^d`.

## Main results

* `phaseMap_zigzag`: a pairing absorbing one output of a copairing renames a tag.
* `absorbsLike_pairing`, `emitsLike_copairing`: the two symmetries.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization.UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ} {a b : Λ} {s u v : ι}

open Emitter Absorber

/-- A two-phase map of one emitter and one absorber. -/
theorem phaseMap_single (c : Emitter Φ lab) (f : Absorber Φ lab) {S T : List ι}
    (h : (S ++ c.tags).Perm (T ++ f.tags)) (hN : (S ++ c.tags).Nodup) (x : Φ.obj (S.map lab)) :
    phaseMap [c] [f] S T x = f.app T (Φ.relabel lab (S ++ c.tags) (T ++ f.tags) (c.app S x)) := by
  have hN' : ((S ++ []) ++ c.tags).Nodup := by simpa using hN
  show f.app T (Φ.relabel lab ((T ++ f.tags) ++ []) (T ++ f.tags)
    (Φ.relabel lab (T ++ (f.tags ++ [])) ((T ++ f.tags) ++ [])
      (Φ.relabel lab (S ++ ([] ++ c.tags)) (T ++ (f.tags ++ []))
        (Φ.relabel lab ((S ++ []) ++ c.tags) (S ++ ([] ++ c.tags))
          (c.app (S ++ []) (Φ.relabel lab S (S ++ []) x)))))) = _
  rw [c.app_relabel (by simp) hN, Φ.relabel_trans (by simp), Φ.relabel_trans (by simpa using h),
    Φ.relabel_trans (by simp), Φ.relabel_trans (by simp)]

/-- The zigzag identity at the last tag. -/
theorem pairing_copairing {S : List ι} (hs : lab s = (a, b)) (hu : lab u = (b, a))
    (hv : lab v = (a, b)) (hN : ((S ++ [s]) ++ [u, v]).Nodup) (x : Φ.obj ((S ++ [s]).map lab)) :
    (Absorber.ofDisc (Φ := Φ) (.pairing a b) rfl [s, u] (by simp [Disc.source, hs, hu])).app
        (S ++ [v])
      (Φ.relabel lab ((S ++ [s]) ++ [u, v]) ((S ++ [v]) ++ [s, u])
        ((Emitter.ofDisc (Φ := Φ) (.copairing b a) rfl [u, v]
          (by simp [Disc.target, hu, hv])).app (S ++ [s]) x)) =
      Φ.perm (IntervalPerm.ofEq (by simp [hs, hv])) x := by
  classical
  have hp : ((S ++ [s]) ++ [u, v]).Perm ((S ++ [s, u]) ++ [v]) := by simp
  have hN₁ : ((S ++ [s, u]) ++ [v]).Nodup := hp.nodup_iff.1 hN
  have hN₂ : ((S ++ [v]) ++ [s, u]).Nodup := by
    refine List.Perm.nodup_iff ?_ |>.1 hN₁
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left S
  have hN₃ : ((S ++ [v]) ++ []).Nodup := by simpa using hN₂.of_append_left
  show Φ.relabel lab ((S ++ [v]) ++ []) (S ++ [v])
      (Φ.slotAct lab (.pairing a b) (by simp [Disc.source, hs, hu]) (O := []) rfl (S ++ [v])
        (Φ.relabel lab _ _ (Φ.slotAct lab (.copairing b a) (I := []) rfl
          (by simp [Disc.target, hu, hv]) (S ++ [s])
          (Φ.relabel lab (S ++ [s]) ((S ++ [s]) ++ []) x)))) = _
  rw [← Φ.relabel_trans (T := (S ++ [s, u]) ++ [v]) (U := (S ++ [v]) ++ [s, u]) hp,
    Φ.relabel_eq_ofEq (List.append_nil _) hN₃, Φ.relabel_swapLast hN₁,
    Φ.relabel_eq_ofEq (List.append_nil _).symm hN.of_append_left,
    Φ.relabel_eq_ofEq (show (S ++ [s]) ++ [u, v] = (S ++ [s, u]) ++ [v] by simp) hN]
  simp only [slotAct, LinearMap.comp_apply, Φ.perm_ofEq_trans]
  have key := Φ.zigzag a b (S.map lab)
    (Φ.perm (IntervalPerm.ofEq (show (S ++ [s]).map lab = S.map lab ++ [(a, b)] by simp [hs])) x)
  simp only [IntervalFunctor.actBetween, Φ.perm_ofEq_trans] at key
  have hlast : ∀ z, Φ.perm (IntervalPerm.swapLast (S.map lab) [(a, b)] []) z =
      Φ.perm (IntervalPerm.ofEq (by simp)) z := by
    intro z
    have h := Φ.relabel_swapLast (S := S) (T := [v]) (U := []) hN₃
      (Φ.perm (IntervalPerm.ofEq (show (S.map lab ++ [(a, b)]) ++ [] =
        ((S ++ [v]) ++ []).map lab by simp [hv])) z)
    rw [Φ.relabel_eq_ofEq (show (S ++ [v]) ++ [] = (S ++ []) ++ [v] by simp) hN₃,
      Φ.perm_ofEq_trans, Φ.perm_ofEq_trans] at h
    have h' := congrArg (Φ.perm (IntervalPerm.ofEq (show ((S ++ []) ++ [v]).map lab =
      (S.map lab ++ []) ++ [(a, b)] by simp [hv]))) h
    rw [Φ.perm_ofEq_trans] at h'
    simp only [Φ.perm_ofEq_trans] at h'
    have hc : ∀ (β : List (Λ × Λ)) (hβ : [v].map lab = β) (w : Φ.obj ((S.map lab ++ β) ++ [])),
        Φ.perm (IntervalPerm.swapLast (S.map lab) β []) w =
          Φ.perm (IntervalPerm.ofEq (by simp [← hβ]))
            (Φ.perm (IntervalPerm.swapLast (S.map lab) ([v].map lab) ([].map lab))
              (Φ.perm (IntervalPerm.ofEq (by simp [← hβ])) w)) := by
      rintro _ rfl w
      rw [Φ.perm_ofEq_self]
      exact congrArg _ (Φ.perm_ofEq_self _ _).symm
    rw [hc _ (by simp [hv])]
    exact h'.symm
  replace key := (congrArg (Φ.perm (IntervalPerm.ofEq _)) (hlast _)).symm.trans key
  have key' := congrArg (Φ.perm (IntervalPerm.ofEq (show S.map lab ++ [(a, b)] =
    (S ++ [v]).map lab by simp [hv]))) key
  erw [Φ.perm_ofEq_trans, Φ.perm_ofEq_trans, Φ.perm_ofEq_trans] at key'
  have gen : ∀ (α : List (Λ × Λ)) (X Y Z W : List (Λ × Λ)) (_ : X = α ++ [(a, b)])
      (_ : Y = α ++ [(a, b)]) (S₁ : List (Λ × Λ)) (_ : S₁ = [s, u].map lab)
      (V₁ : List (Λ × Λ)) (_ : V₁ = [v].map lab)
      (_ : S₁ = [(a, b), (b, a)]) (_ : V₁ = [(a, b)]) (x : Φ.obj Z)
      (p₁ : Z = X ++ Disc.source (.copairing b a))
      (p₂ : X ++ Disc.target (.copairing b a) = (α ++ S₁) ++ V₁)
      (p₃ : (α ++ V₁) ++ S₁ = Y ++ Disc.source (.pairing a b))
      (p₄ : Y ++ Disc.target (.pairing a b) = W)
      (q₁ : Z = (α ++ [(a, b)]) ++ Disc.source (.copairing b a))
      (q₂ : (α ++ [(a, b)]) ++ Disc.target (.copairing b a) =
        (α ++ Disc.source (.pairing a b)) ++ [(a, b)])
      (q₄ : (α ++ [(a, b)]) ++ Disc.target (.pairing a b) = W),
      Φ.perm (IntervalPerm.ofEq p₄) (Φ.act (.pairing a b) Y (Φ.perm (IntervalPerm.ofEq p₃)
          (Φ.perm (IntervalPerm.swapLast α S₁ V₁) (Φ.perm (IntervalPerm.ofEq p₂)
            (Φ.act (.copairing b a) X (Φ.perm (IntervalPerm.ofEq p₁) x)))))) =
        Φ.perm (IntervalPerm.ofEq q₄) (Φ.act (.pairing a b) (α ++ [(a, b)])
          (Φ.perm (IntervalPerm.swapLast α (Disc.source (.pairing a b)) [(a, b)])
            (Φ.perm (IntervalPerm.ofEq q₂)
              (Φ.act (.copairing b a) (α ++ [(a, b)]) (Φ.perm (IntervalPerm.ofEq q₁) x))))) := by
    rintro α _ _ Z W rfl rfl _ _ _ _ rfl rfl x _ _ _ _ _ _ _
    congr 2
    exact Φ.perm_ofEq_self _ _
  exact (gen (S.map lab) _ _ _ _ (by simp [hs]) (by simp [hv]) _ rfl _ rfl (by simp [hs, hu])
    (by simp [hv]) x _ _ _ _ _ _ _).trans key'

/-- A pairing absorbing the first output of a copairing renames the tag `s` into the second
output `v`. -/
theorem phaseMap_zigzag {j : ι → ι} (hj : ∀ i, lab (j i) = lab i) (hinj : Function.Injective j)
    (hs : lab s = (a, b)) (hu : lab u = (b, a)) (hv : lab v = (a, b)) (hjs : j s = v) {U V : List ι}
    (hfix : ∀ t ∈ U, t ≠ s → j t = t) (hsv : s ≠ v)
    (hp : (U ++ [u, v]).Perm (V ++ [s, u])) (hN : (U ++ [u, v]).Nodup) (z : Φ.obj (U.map lab)) :
    phaseMap [Emitter.ofDisc (Φ := Φ) (.copairing b a) rfl [u, v] (by simp [Disc.target, hu, hv])]
        [Absorber.ofDisc (.pairing a b) rfl [s, u] (by simp [Disc.source, hs, hu])] U V z =
      Φ.relabel lab (U.map j) V (retag hj U z) := by
  classical
  have hN' := hp.nodup_iff.1 hN
  have hsu : s ≠ u := by simpa using hN'.of_append_right
  have hsU : s ∈ U := by
    have h : s ∈ U ++ [u, v] := hp.mem_iff.2 (by simp)
    simpa [hsu, hsv] using h
  set S := U.erase s with hSdef
  have hU : U.Perm (S ++ [s]) :=
    (List.perm_cons_erase hsU).trans (List.perm_append_singleton s S).symm
  have hV : (S ++ [v]).Perm V := List.perm_iff_count.2 fun t => by
    have h₁ := hp.count_eq t
    have h₂ := hU.count_eq t
    simp only [List.count_append, List.count_cons, List.count_nil] at h₁ h₂ ⊢
    omega
  have hM : ((S ++ [s]) ++ [u, v]).Nodup := (hU.append_right _).nodup_iff.1 hN
  have hq : ((S ++ [s]) ++ [u, v]).Perm ((S ++ [v]) ++ [s, u]) :=
    ((hU.append_right _).symm.trans hp).trans (hV.append_right _).symm
  have hS : (S ++ [s]).map j = S ++ [v] := by
    rw [List.map_append, List.map_singleton, hjs]
    conv_rhs => rw [← List.map_id' S]
    refine congrArg (· ++ [v])
      (List.map_congr_left fun t ht => hfix t (List.mem_of_mem_erase ht) ?_)
    exact fun e => (List.nodup_append.1 hM.of_append_left).2.2 t ht s (by simp) e
  have hz : Φ.relabel lab (S ++ [s]) U (Φ.relabel lab U (S ++ [s]) z) = z := by
    rw [Φ.relabel_trans hU, Φ.relabel_refl hN.of_append_left]
  conv_lhs => rw [← hz]
  rw [phaseMap_relabel hU.symm hV
    (show ((S ++ [s]) ++ ([] ++ [u, v])).Perm ((S ++ [v]) ++ ([s, u] ++ [])) by simpa using hq)
    (show ((S ++ [s]) ++ ([] ++ [u, v])).Nodup by simpa using hM)]
  refine (congrArg _ ((phaseMap_single _ _ hq hM _).trans
    (pairing_copairing hs hu hv hM _))).trans ?_
  have key := congrArg (Φ.relabel lab ((S ++ [s]).map j) V)
    (retag_relabel (Φ := Φ) hj hinj U (S ++ [s]) z)
  rw [Φ.relabel_trans (hU.map j)] at key
  rw [key]
  have gen : ∀ (W : List ι) (e : W = S ++ [v]) (y : Φ.obj (W.map lab)),
      Φ.relabel lab (S ++ [v]) V (Φ.perm (IntervalPerm.ofEq (congrArg (List.map lab) e)) y) =
        Φ.relabel lab W V y := by
    rintro _ rfl y
    rw [Φ.perm_ofEq_self]
  rw [← gen _ hS (retag hj (S ++ [s]) _), retag, Φ.perm_ofEq_trans]

/-- The pairing is symmetric. -/
theorem absorbsLike_pairing (hs : lab s = (a, b)) (hu : lab u = (b, a)) :
    AbsorbsLike
      [Absorber.ofDisc (Φ := Φ) (lab := lab) (.pairing a b) rfl [s, u]
        (by simp [Disc.source, hs, hu])]
      0 [Absorber.ofDisc (.pairing b a) rfl [u, s] (by simp [Disc.source, hs, hu])] := by
  refine ⟨(List.Perm.swap u s []).append_right [], fun S hN x => ?_⟩
  have hp : (S ++ [s, u]).Perm (S ++ [u, s]) := (List.Perm.swap _ _ _).append_left S
  have hN₁ : (S ++ [s, u]).Nodup := hN
  rw [Int.negOnePow_zero, one_smul]
  show Φ.relabel lab (S ++ []) S (Φ.slotAct lab (.pairing a b) _ (O := []) rfl S
      (Φ.relabel lab ((S ++ [s, u]) ++ []) (S ++ [s, u])
        (Φ.relabel lab (S ++ ([s, u] ++ [])) ((S ++ [s, u]) ++ []) x))) =
    Φ.relabel lab (S ++ []) S (Φ.slotAct lab (.pairing b a) _ (O := []) rfl S
      (Φ.relabel lab ((S ++ [u, s]) ++ []) (S ++ [u, s])
        (Φ.relabel lab (S ++ ([u, s] ++ [])) ((S ++ [u, s]) ++ [])
          (Φ.relabel lab (S ++ ([s, u] ++ [])) (S ++ ([u, s] ++ [])) x))))
  have hq : (S ++ ([s, u] ++ [])).Perm (S ++ ([u, s] ++ [])) :=
    (by simpa using hp : (S ++ ([s, u] ++ [])).Perm (S ++ ([u, s] ++ [])))
  erw [Φ.relabel_trans (show (S ++ ([s, u] ++ [])).Perm ((S ++ [s, u]) ++ []) by simp),
    Φ.relabel_trans hq,
    Φ.relabel_trans (show (S ++ ([s, u] ++ [])).Perm ((S ++ [u, s]) ++ []) by simpa using hp)]
  refine congrArg _ ?_
  have hx : Φ.relabel lab (S ++ ([s, u] ++ [])) (S ++ [u, s]) x =
      Φ.relabel lab (S ++ [s, u]) (S ++ [u, s])
        (Φ.relabel lab (S ++ ([s, u] ++ [])) (S ++ [s, u]) x) :=
    (Φ.relabel_trans (show (S ++ ([s, u] ++ [])).Perm (S ++ [s, u]) by simp) x).symm
  rw [hx]
  generalize Φ.relabel lab (S ++ ([s, u] ++ [])) (S ++ [s, u]) x = y
  have hσ : ((IntervalPerm.ofEq List.map_append).trans
      (((IntervalPerm.refl (S.map lab)).append
          (((IntervalPerm.ofEq (show [s, u].map lab = [s].map lab ++ [u].map lab from rfl)).trans
            (IntervalPerm.swap ([s].map lab) ([u].map lab))).trans
          (IntervalPerm.ofEq (show [u].map lab ++ [s].map lab = [u, s].map lab from rfl)))).trans
        (IntervalPerm.ofEq List.map_append.symm)) :
      IntervalPerm ((S ++ [s, u]).map lab) ((S ++ [u, s]).map lab)).KeepsTags lab :=
    IntervalPerm.keepsTags_refl.append (IntervalPerm.keepsTags_swap [s] [u])
  rw [Φ.relabel_eq_perm hp hN₁ hσ]
  simp only [slotAct, LinearMap.comp_apply, Φ.perm_ofEq_trans, Φ.perm_trans]
  refine congrArg _ ?_
  have gen : ∀ (A B : List (Λ × Λ)) (_ : A = [(a, b)]) (_ : B = [(b, a)]) (X : List (Λ × Λ))
      (y : Φ.obj X) (p₁ : X = S.map lab ++ Disc.source (.pairing a b))
      (p₂ : X = S.map lab ++ (A ++ B)) (p₃ : S.map lab ++ (B ++ A) =
        S.map lab ++ Disc.source (.pairing b a)),
      Φ.act (.pairing a b) (S.map lab) (Φ.perm (IntervalPerm.ofEq p₁) y) =
        Φ.act (.pairing b a) (S.map lab) (Φ.perm (IntervalPerm.ofEq p₃)
          (Φ.perm ((IntervalPerm.refl (S.map lab)).append (IntervalPerm.swap A B))
            (Φ.perm (IntervalPerm.ofEq p₂) y))) := by
    rintro _ _ rfl rfl X y p₁ p₂ p₃
    exact (Φ.pairing_symm a b _ _).trans (congrArg _ (Φ.perm_ofEq_self _ _).symm)
  exact gen ([s].map lab) ([u].map lab) (by simp [hs]) (by simp [hu]) _ y _ _ _

/-- A two-phase map of one emitter alone. -/
theorem emit_single (c : Emitter Φ lab) {S : List ι} (hN : (S ++ c.tags).Nodup)
    (x : Φ.obj (S.map lab)) : emit [c] S x = c.app S x := by
  show Φ.relabel lab ((S ++ []) ++ c.tags) (S ++ ([] ++ c.tags))
    (c.app (S ++ []) (Φ.relabel lab S (S ++ []) x)) = _
  rw [c.app_relabel (by simp) hN, Φ.relabel_trans (by simp)]
  exact Φ.relabel_refl hN _

/-- Exchanging the outputs of the copairing costs `(-1) ^ d`. -/
theorem emitsLike_copairing (hu : lab u = (a, b)) (hv : lab v = (b, a)) :
    EmitsLike
      [Emitter.ofDisc (Φ := Φ) (lab := lab) (.copairing a b) rfl [u, v]
        (by simp [Disc.target, hu, hv])]
      dim [Emitter.ofDisc (.copairing b a) rfl [v, u] (by simp [Disc.target, hu, hv])] := by
  classical
  refine ⟨List.Perm.swap v u [], fun S hN x => ?_⟩
  replace hN : (S ++ [u, v]).Nodup := hN
  have hp : (S ++ [u, v]).Perm (S ++ [v, u]) := (List.Perm.swap _ _ _).append_left S
  rw [emit_single _ hN, emit_single _ (hp.nodup_iff.1 hN)]
  erw [Emitter.ofDisc_app _ _ _ hN.of_append_left, Emitter.ofDisc_app _ _ _ hN.of_append_left]
  show Φ.relabel lab (S ++ [u, v]) (S ++ [v, u]) _ = _
  have hσ : ((IntervalPerm.ofEq List.map_append).trans
      (((IntervalPerm.refl (S.map lab)).append
          (((IntervalPerm.ofEq (show [u, v].map lab = [u].map lab ++ [v].map lab from rfl)).trans
            (IntervalPerm.swap ([u].map lab) ([v].map lab))).trans
          (IntervalPerm.ofEq (show [v].map lab ++ [u].map lab = [v, u].map lab from rfl)))).trans
        (IntervalPerm.ofEq List.map_append.symm)) :
      IntervalPerm ((S ++ [u, v]).map lab) ((S ++ [v, u]).map lab)).KeepsTags lab :=
    IntervalPerm.keepsTags_refl.append (IntervalPerm.keepsTags_swap [u] [v])
  rw [Φ.relabel_eq_perm hp hN hσ]
  simp only [Φ.perm_trans, Φ.perm_ofEq_trans]
  have gen : ∀ (A B : List (Λ × Λ)) (_ : A = [(a, b)]) (_ : B = [(b, a)]) (Y : List (Λ × Λ))
      (p₁ : S.map lab ++ Disc.target (.copairing a b) = S.map lab ++ (A ++ B))
      (p₂ : S.map lab ++ (B ++ A) = Y) (p₃ : S.map lab ++ Disc.target (.copairing b a) = Y)
      (z : Φ.obj (S.map lab ++ [])),
      Φ.perm (IntervalPerm.ofEq p₂)
          (Φ.perm ((IntervalPerm.refl (S.map lab)).append (IntervalPerm.swap A B))
            (Φ.perm (IntervalPerm.ofEq p₁) (Φ.act (.copairing a b) (S.map lab) z))) =
        dim.negOnePow • Φ.perm (IntervalPerm.ofEq p₃) (Φ.act (.copairing b a) (S.map lab) z) := by
    rintro _ _ rfl rfl Y p₁ p₂ p₃ z
    erw [Φ.perm_ofEq_self]
    erw [Φ.copairing_symm a b (S.map lab) z, LinearMap.map_smul_of_tower]
    rfl
  exact gen ([u].map lab) ([v].map lab) (by simp [hu]) (by simp [hv]) _ _ _ _ _

end ChainFactorization.UnitalExtendedCalabiYau
