/-
The operation inside the functional of a closed disc.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.Zigzag

/-!
# Operations inside functionals of discs

On named intervals the functional of a disc with at least three slots is the operation on all but
the last slot followed by a pairing with the last one.  A copairing at that last slot turns the
functional back into the operation.

## Main results

* `discFunctional_app_eq`: the functional is the operation followed by the pairing.
* `discFunctional_copairing`: a copairing at the closing slot gives back the operation.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization

variable {Λ : Type u}

/-- A closed path is its arcs and the closing interval. -/
theorem closedArcs_of_ne_nil : ∀ {M : List Λ} (h : M ≠ []),
    closedArcs M = arcs M ++ [(M.getLast h, M.head h)]
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

namespace UnitalExtendedCalabiYau

open IntervalFunctor Emitter Absorber

variable {ι : Type t} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ} {M : List Λ}
  (hM : 3 ≤ M.length) {n : ℤ}

/-- The functional of a disc is the operation on its first slots followed by the pairing with the
last one. -/
theorem discFunctional_app_eq (hne : M ≠ [])
    (e : (((M.length - 3 : ℕ) : ℤ) + dim) = n) {I : List ι} {o z : ι}
    (hI : I.map lab = arcs M) (hz : lab z = (M.getLast hne, M.head hne))
    (ho : lab o = (M.head hne, M.getLast hne)) {S : List ι}
    (hN : (((S ++ [z]) ++ I) ++ [o]).Nodup) (x : Φ.obj ((S ++ (I ++ [z])).map lab)) :
    (Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (I ++ [z])
        (by rw [List.map_append, hI, List.map_singleton, hz, closedArcs_of_ne_nil hne])).app S x =
      discSign dim M.length •
        (Absorber.ofDisc (Φ := Φ) (.pairing (M.head hne) (M.getLast hne)) rfl [o, z]
            (by simp [Disc.source, ho, hz])).app S
          (Φ.relabel lab ((S ++ [z]) ++ [o]) (S ++ [o, z])
            (Φ.slotAct lab (.mult M hM) hI
              (show [o].map lab = _ by simp [Disc.target, span, ho]) (S ++ [z])
              (Φ.relabel lab (S ++ (I ++ [z])) ((S ++ [z]) ++ I) x))) := by
  classical
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h₁ : ((S ++ I) ++ [z]).Perm ((S ++ [z]) ++ I) := by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left S
  have h₂ : ((S ++ I) ++ [z]).Nodup := h₁.nodup_iff.2 hN.of_append_left
  have h₃ : ((S ++ [z]) ++ [o]).Nodup :=
    hN.sublist ((List.sublist_append_left _ _).append_right [o])
  have h₄ : ((S ++ [z]) ++ [o]).Perm ((S ++ [o]) ++ [z]) := by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left S
  have h₅ : ((S ++ [o]) ++ [z]).Nodup := h₄.nodup_iff.1 h₃
  have h₆ : (S ++ []).Nodup := by simpa using h₃.of_append_left.of_append_left
  have h₇ : (S ++ (I ++ [z])).Nodup := by simpa using h₂
  rw [← Φ.relabel_trans (T := (S ++ I) ++ [z]) (U := (S ++ [z]) ++ I) (by simp) x,
    Φ.relabel_eq_ofEq (List.append_assoc S I [z]).symm h₇,
    Φ.relabel_swapLast h₂, ← Φ.relabel_trans (T := (S ++ [o]) ++ [z]) (U := S ++ [o, z]) h₄,
    Φ.relabel_swapLast h₃, Φ.relabel_eq_ofEq (show (S ++ [o]) ++ [z] = S ++ [o, z] by simp) h₅]
  show Φ.perm _ ((Φ.discFunctional (a :: L) hne).app (S.map lab) (Φ.perm _ x)) =
    discSign dim _ • Φ.relabel lab (S ++ []) S (Φ.slotAct lab _ _ (O := []) rfl S _)
  rw [discFunctional_eq_closedOperation Φ a L hM, Φ.relabel_eq_ofEq (List.append_nil S) h₆,
    LinearMap.map_smul_of_tower]
  congr 1
  simp only [slotAct, IntervalFunctor.closedOperation, IntervalFunctor.actBetween,
    LinearMap.comp_apply, Φ.perm_ofEq_trans]
  have gen : ∀ (α γ A Z O : List (Λ × Λ)) (_ : A = arcs (a :: L))
      (_ : Z = [((a :: L).getLast hne, a)]) (_ : O = [(a, (a :: L).getLast hne)])
      (_ : γ = α ++ Z) (X Y : List (Λ × Λ)) (x : Φ.obj X)
      (p₁ : X = (α ++ arcs (a :: L)) ++ [((a :: L).getLast hne, a)])
      (p₂ : (α ++ [(a, (a :: L).getLast hne)]) ++ [((a :: L).getLast hne, a)] =
        α ++ Disc.source (.pairing a ((a :: L).getLast hne)))
      (p₃ : α ++ Disc.target (.pairing a ((a :: L).getLast hne)) = Y)
      (q₁ : X = (α ++ A) ++ Z) (q₂ : (α ++ Z) ++ A = γ ++ Disc.source (.mult (a :: L) hM))
      (q₃ : γ ++ Disc.target (.mult (a :: L) hM) = (α ++ Z) ++ O)
      (q₄ : (α ++ O) ++ Z = α ++ Disc.source (.pairing a ((a :: L).getLast hne))),
      Φ.perm (IntervalPerm.ofEq p₃) (Φ.act (.pairing a ((a :: L).getLast hne)) α
          (Φ.perm (IntervalPerm.ofEq p₂)
            (Φ.perm (IntervalPerm.swapLast α [((a :: L).getLast hne, a)]
                [(a, (a :: L).getLast hne)])
              (Φ.act (.mult (a :: L) hM) (α ++ [((a :: L).getLast hne, a)])
                (Φ.perm (IntervalPerm.swapLast α (arcs (a :: L)) [((a :: L).getLast hne, a)])
                  (Φ.perm (IntervalPerm.ofEq p₁) x)))))) =
        Φ.perm (IntervalPerm.ofEq p₃) (Φ.act (.pairing a ((a :: L).getLast hne)) α
          (Φ.perm (IntervalPerm.ofEq q₄) (Φ.perm (IntervalPerm.swapLast α Z O)
            (Φ.perm (IntervalPerm.ofEq q₃) (Φ.act (.mult (a :: L) hM) γ
              (Φ.perm (IntervalPerm.ofEq q₂) (Φ.perm (IntervalPerm.swapLast α A Z)
                (Φ.perm (IntervalPerm.ofEq q₁) x)))))))) := by
    rintro α _ _ _ _ rfl rfl rfl rfl X Y x _ _ _ _ _ _ _
    congr 3
    refine Eq.trans ?_ (congrArg _ (Φ.perm_ofEq_self _ _).symm)
    congr 2
    exact (Φ.perm_ofEq_self _ _).symm
  refine (congrArg _ (congrArg _ (Φ.perm_ofEq_trans _ _ x))).trans ?_
  exact gen (S.map lab) ((S ++ [z]).map lab) (I.map lab) ([z].map lab) ([o].map lab)
    hI (by simp [hz])
    (by simp [ho]) List.map_append _ _ x _ _ _ _ _ _ _

/-- A copairing at the closing slot of a disc turns its functional into the operation. -/
theorem discFunctional_copairing (hne : M ≠ [])
    (e : (((M.length - 3 : ℕ) : ℤ) + dim) = n) {I : List ι} {o u v : ι}
    (hI : I.map lab = arcs M) (hu : lab u = (M.getLast hne, M.head hne))
    (hv : lab v = (M.head hne, M.getLast hne)) (ho : lab o = (M.head hne, M.getLast hne))
    {S : List ι} (hN : (((S ++ I) ++ [u, v]) ++ [o]).Nodup) (x : Φ.obj ((S ++ I).map lab)) :
    (Absorber.ofOperator ((Φ.discFunctional M hne).castDeg e) (I ++ [u])
        (by rw [List.map_append, hI, List.map_singleton, hu, closedArcs_of_ne_nil hne])).app
        (S ++ [v])
      (Φ.relabel lab ((S ++ I) ++ [u, v]) ((S ++ [v]) ++ (I ++ [u]))
        ((Emitter.ofDisc (Φ := Φ) (.copairing (M.getLast hne) (M.head hne)) rfl [u, v]
          (by simp [Disc.target, hu, hv])).app (S ++ I) x)) =
      ((M.length : ℤ) + 1).negOnePow •
        Φ.slotAct lab (.mult M hM) hI
          (show [v].map lab = _ by simp [Disc.target, span, hv]) S x := by
  classical
  have p₁ : ((S ++ I) ++ [u, v]).Perm ((S ++ [v]) ++ (I ++ [u])) :=
    List.perm_iff_count.2 fun t => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have p₂ : ((S ++ I) ++ [u, v]).Perm ((S ++ [u, v]) ++ I) := List.perm_iff_count.2 fun t => by
    simp only [List.count_append]; omega
  have p₃ : (S ++ [u, v]).Perm ((S ++ [v]) ++ [u]) := List.perm_iff_count.2 fun t => by
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have n₁ : (((S ++ [v]) ++ [u]) ++ I ++ [o]).Nodup :=
    (((p₂.trans (p₃.append_right I)).append_right [o]).nodup_iff.1 hN)
  have n₂ : ((S ++ [u, v]) ++ I).Nodup := p₂.nodup_iff.1 hN.of_append_left
  have n₃ : ((S ++ [o]) ++ [u, v]).Nodup := by
    refine (List.Perm.nodup_iff ?_).1
      (hN.sublist (((List.sublist_append_left S I).append_right [u, v]).append_right [o]))
    exact List.perm_iff_count.2 fun t => by simp only [List.count_append]; omega
  have n₄ : ((S ++ [u, v]) ++ [o]).Nodup :=
    hN.sublist (((List.sublist_append_left S I).append_right [u, v]).append_right [o])
  rw [discFunctional_app_eq hM hne e hI hu ho n₁]
  erw [Φ.relabel_trans p₁,
    ← Φ.relabel_trans (T := (S ++ [u, v]) ++ I) (U := ((S ++ [v]) ++ [u]) ++ I) p₂,
    Φ.slotAct_relabel p₃ n₂ n₄]
  show discSign dim M.length • (Absorber.ofDisc (Φ := Φ) (.pairing (M.head hne) (M.getLast hne))
      rfl [o, u] (by simp [Disc.source, ho, hu])).app (S ++ [v]) (Φ.relabel lab _ _
    (Φ.relabel lab _ _ (Φ.slotAct lab (.mult M hM) hI
      (show [o].map lab = _ by simp [Disc.target, span, ho]) (S ++ [u, v])
      (Φ.relabel lab ((S ++ I) ++ [u, v]) _
        (Φ.slotAct lab (.copairing (M.getLast hne) (M.head hne)) (I := []) rfl
          (show [u, v].map lab = _ by simp [Disc.target, hu, hv]) (S ++ I)
          (Φ.relabel lab (S ++ I) ((S ++ I) ++ []) x)))))) = _
  have hS : (S ++ []).Nodup := by simpa using n₃.of_append_left.of_append_left
  have hSI : ((S ++ []) ++ I).Nodup := by simpa using hN.of_append_left.of_append_left
  have key := Φ.slotAct_slotAct (g := .copairing (M.getLast hne) (M.head hne)) (h := .mult M hM)
    (S := S) (I := []) (O := [u, v]) (J := I) (M := [o]) (hI := rfl)
    (hO := show [u, v].map lab = _ by simp [Disc.target, hu, hv]) (hJ := hI)
    (hM := show [o].map lab = _ by simp [Disc.target, span, ho]) (lab := lab) hSI
    hN.of_append_left (by
      simpa using hN.sublist
        (((List.sublist_append_left S I).trans (List.sublist_append_left _ _)).append_right [o]))
    n₃ (Φ.relabel lab (S ++ I) ((S ++ []) ++ I) x)
  rw [Φ.relabel_trans (by simp)] at key
  rw [key]
  have hh : Φ.slotAct lab (.mult M hM) hI (show [o].map lab = _ by simp [Disc.target, span, ho])
      (S ++ []) (Φ.relabel lab (S ++ I) ((S ++ []) ++ I) x) =
    Φ.relabel lab (S ++ [o]) ((S ++ []) ++ [o])
      (Φ.slotAct lab (.mult M hM) hI (show [o].map lab = _ by simp [Disc.target, span, ho]) S x) :=
    Φ.slotAct_relabel (by simp) hN.of_append_left.of_append_left n₃.of_append_left x
  rw [hh, Φ.relabel_trans (S := S ++ [o]) (T := (S ++ []) ++ [o]) (by simp)]
  simp only [LinearMap.map_smul_of_tower, smul_smul]
  rw [Φ.relabel_trans (List.perm_iff_count.2 fun t => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega),
    Φ.relabel_trans (List.perm_iff_count.2 fun t => by
      simp only [List.count_append, List.count_cons, List.count_nil]; omega)]
  erw [pairing_copairing (Φ := Φ) ho hu hv n₃]
  congr 1
  · simp only [discSign, Disc.deg, ← Int.negOnePow_add]
    rw [Int.negOnePow_eq_iff]
    exact ⟨dim * 2, by ring⟩
  · simp only [slotAct, LinearMap.comp_apply, Φ.perm_ofEq_trans]

end UnitalExtendedCalabiYau

end ChainFactorization
