import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GammaGround
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GroundPoints

/-!
# Reversals from caps and cups of points

Over the ground of a Segal diagram, caps and cups of the chains of points of length at most one
for a map of the ground calculus, natural along paths and restrictions, give a reversal on the
families of chains, whose points are the families of points.

## Main definitions and results

* `HigherCat.GammaFibred.PointPairs`, `HigherCat.GammaFibred.PointPairs.reversal`
* `HigherCat.GammaFibred.PointPairs.isMap_reversal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita SquareData Bridge

variable {A B : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  {hA : IsSegalDiagram A} {hB : IsSegalDiagram B}

/-- The chain of a point determines the point. -/
theorem groundPoint_injective (n : ℕ) :
    Function.Injective (groundPoint hA : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n → _) := by
  intro z z' e
  obtain ⟨-, e'⟩ := (Fam.mk.injEq ..).mp e
  have e'' : (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋n⦌))) =
      ⟨z'⟩ := congrFun (eq_of_heq e') 0
  have e₃ := congrArg HoPoint.point e''
  exact e₃

/-- The family of a point determines the point. -/
theorem groundFamily_injective (n : ℕ) :
    Function.Injective (groundFamily hA : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n → _) := by
  intro z z' e
  have e' := congrArg (fun x : WeakCalculus.Family (groundCalculus hA) n => x.pt (𝟙 ⦋n⦌)) e
  exact groundPoint_injective n
    (((groundCalculus hA).res_id _).symm.trans (e'.trans ((groundCalculus hA).res_id _)))

/-- A map of weak calculi sends the natural family of an arrow to that of its image. -/
theorem familyHom_of {E E' : WeakCalculus.{u}} (F : E.Hom E') {n : ℕ} (f : E.Mor n) :
    F.familyHom (WeakCalculus.FamilyHom.of f) = WeakCalculus.FamilyHom.of (F.mor f) :=
  WeakCalculus.FamilyHom.ext_id
    ((F.family_of _).trans (congrArg WeakCalculus.Family.of (F.src_mor f).symm))
    ((F.family_of _).trans (congrArg WeakCalculus.Family.of (F.tgt_mor f).symm)) (F.mor_resM _ f)

/-- Composable natural families have composable components. -/
theorem tgt_app_eq_src_app {E : WeakCalculus.{u}} {m n : ℕ} (f g : WeakCalculus.FamilyHom E n)
    (h : f.cod = g.dom) (θ : ⦋m⦌ ⟶ ⦋n⦌) : E.tgt (f.app θ) = E.src (g.app θ) := by
  rw [f.tgt_app, g.src_app, h]

/-- Caps and cups of the chains of points of length at most one. -/
structure PointPairs (σ : (groundCalculus hA).Hom (groundCalculus hA)) : Type u where
  /-- The cap. -/
  cap {a : ℕ} : a ≤ 1 → levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a → (weakCalculus hA).Mor a
  /-- The cup. -/
  cup {a : ℕ} : a ≤ 1 → levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a → (weakCalculus hA).Mor a
  src_cap {a : ℕ} (ha : a ≤ 1) (z) : (weakCalculus hA).src (cap ha z) =
    (weakCalculus hA).ten ((groundHom hA).ob (groundPoint hA z))
      ((groundHom hA).ob (σ.ob (groundPoint hA z)))
  tgt_cap {a : ℕ} (ha : a ≤ 1) (z) : (weakCalculus hA).tgt (cap ha z) = (weakCalculus hA).unit a
  src_cup {a : ℕ} (ha : a ≤ 1) (z) : (weakCalculus hA).src (cup ha z) = (weakCalculus hA).unit a
  tgt_cup {a : ℕ} (ha : a ≤ 1) (z) : (weakCalculus hA).tgt (cup ha z) =
    (weakCalculus hA).ten ((groundHom hA).ob (σ.ob (groundPoint hA z)))
      ((groundHom hA).ob (groundPoint hA z))
  resM_cap (v : ⦋0⦌ ⟶ ⦋1⦌) (z) : (weakCalculus hA).resM v (cap le_rfl z) =
    cap (Nat.zero_le 1) (levelMap v z)
  snake {a : ℕ} (ha : a ≤ 1) (z) : ∀ h, (weakCalculus hA).toSquareData.IsIso
    ((weakCalculus hA).comp
      ((weakCalculus hA).tenM ((weakCalculus hA).one ((groundHom hA).ob (groundPoint hA z)))
        (cup ha z))
      ((weakCalculus hA).tenM (cap ha z)
        ((weakCalculus hA).one ((groundHom hA).ob (groundPoint hA z)))) h)
  snake' {a : ℕ} (ha : a ≤ 1) (z) : ∀ h, (weakCalculus hA).toSquareData.IsIso
    ((weakCalculus hA).comp
      ((weakCalculus hA).tenM (cup ha z)
        ((weakCalculus hA).one ((groundHom hA).ob (σ.ob (groundPoint hA z)))))
      ((weakCalculus hA).tenM
        ((weakCalculus hA).one ((groundHom hA).ob (σ.ob (groundPoint hA z)))) (cap ha z)) h)
  comp_cap (z z' : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 0) (t : (groundCalculus hA).Mor 0) :
    (groundCalculus hA).src t = groundPoint hA z → (groundCalculus hA).tgt t = groundPoint hA z' →
      ∀ h, (weakCalculus hA).comp
        ((weakCalculus hA).tenM ((groundHom hA).mor t) ((groundHom hA).mor (σ.mor t)))
        (cap (Nat.zero_le 1) z') h = cap (Nat.zero_le 1) z

namespace PointPairs

variable {σ : (groundCalculus hA).Hom (groundCalculus hA)} (K : PointPairs σ)

/-- The families of points of length at most one. -/
def IsPointFamily {n : ℕ} (x : WeakCalculus.Family (groundCalculus hA) n) : Prop :=
  n ≤ 1 ∧ ∃ z, groundFamily hA z = x

open Classical in
/-- The cap of a family: that of its point, if it has one. -/
noncomputable def capFamily {n : ℕ} (x : WeakCalculus.Family (groundCalculus hA) n) :
    WeakCalculus.FamilyHom (weakCalculus hA) n :=
  if h : IsPointFamily x then WeakCalculus.FamilyHom.of (K.cap h.1 h.2.choose)
  else WeakCalculus.FamilyHom.id ((groundHom hA).family x)

open Classical in
/-- The cup of a family: that of its point, if it has one. -/
noncomputable def cupFamily {n : ℕ} (x : WeakCalculus.Family (groundCalculus hA) n) :
    WeakCalculus.FamilyHom (weakCalculus hA) n :=
  if h : IsPointFamily x then WeakCalculus.FamilyHom.of (K.cup h.1 h.2.choose)
  else WeakCalculus.FamilyHom.id ((groundHom hA).family x)

/-- The cap of the family of a point is that of the point. -/
theorem capFamily_groundFamily {n : ℕ} (hn : n ≤ 1) (z) :
    K.capFamily (groundFamily hA (n := n) z) = WeakCalculus.FamilyHom.of (K.cap hn z) := by
  have h : IsPointFamily (groundFamily hA (n := n) z) := ⟨hn, z, rfl⟩
  rw [capFamily, dif_pos h, groundFamily_injective n h.2.choose_spec]

/-- The cup of the family of a point is that of the point. -/
theorem cupFamily_groundFamily {n : ℕ} (hn : n ≤ 1) (z) :
    K.cupFamily (groundFamily hA (n := n) z) = WeakCalculus.FamilyHom.of (K.cup hn z) := by
  have h : IsPointFamily (groundFamily hA (n := n) z) := ⟨hn, z, rfl⟩
  rw [cupFamily, dif_pos h, groundFamily_injective n h.2.choose_spec]

/-- **The reversal of caps and cups of points.** -/
noncomputable def reversal : (gammaGround hA).Reversal where
  σ := σ.families
  isPath_σ {_ f} hf := σ.isPath_familyHom (f := f) hf
  IsPoint := IsPointFamily
  cap := K.capFamily
  cup := K.cupFamily
  isPoint_res := by
    rintro v _ ⟨-, z, rfl⟩
    exact ⟨Nat.zero_le 1, levelMap v z, (restrict_groundFamily hA v z).symm⟩
  cap_res := by
    rintro v _ ⟨hn, z, rfl⟩
    change (K.capFamily (groundFamily hA z)).restrict v =
      K.capFamily ((groundFamily hA z).restrict v)
    rw [restrict_groundFamily, capFamily_groundFamily K hn,
      capFamily_groundFamily K (Nat.zero_le 1), WeakCalculus.FamilyHom.restrict_of]
    exact congrArg WeakCalculus.FamilyHom.of (K.resM_cap v z)
  src_cap := by
    rintro n _ ⟨hn, z, rfl⟩
    change (K.capFamily (groundFamily hA z)).dom = ((groundHom hA).family _).tensor
      ((groundHom hA).family (σ.family (groundFamily hA z)))
    rw [capFamily_groundFamily K hn, groundFamily, σ.family_of, (groundHom hA).family_of,
      (groundHom hA).family_of, WeakCalculus.Family.tensor_of]
    exact congrArg WeakCalculus.Family.of (K.src_cap hn z)
  tgt_cap := by
    rintro n _ ⟨hn, z, rfl⟩
    change (K.capFamily (groundFamily hA z)).cod = _
    rw [capFamily_groundFamily K hn]
    exact congrArg WeakCalculus.Family.of (K.tgt_cap hn z)
  src_cup := by
    rintro n _ ⟨hn, z, rfl⟩
    change (K.cupFamily (groundFamily hA z)).dom = _
    rw [cupFamily_groundFamily K hn]
    exact congrArg WeakCalculus.Family.of (K.src_cup hn z)
  tgt_cup := by
    rintro n _ ⟨hn, z, rfl⟩
    change (K.cupFamily (groundFamily hA z)).cod = ((groundHom hA).family
      (σ.family (groundFamily hA z))).tensor ((groundHom hA).family _)
    rw [cupFamily_groundFamily K hn, groundFamily, σ.family_of, (groundHom hA).family_of,
      (groundHom hA).family_of, WeakCalculus.Family.tensor_of]
    exact congrArg WeakCalculus.Family.of (K.tgt_cup hn z)
  snake := by
    rintro n _ ⟨hn, z, rfl⟩ h
    refine (WeakCalculus.families_isIso_iff _ _).2 ?_
    have hp : ((groundHom hA).family (groundFamily hA z)).pt (𝟙 ⦋n⦌) =
        (groundHom hA).ob (groundPoint hA z) :=
      congrArg (groundHom hA).ob ((groundCalculus hA).res_id _)
    have hcap : (K.capFamily (groundFamily hA z)).app (𝟙 ⦋n⦌) = K.cap hn z := by
      rw [capFamily_groundFamily K hn]; exact (weakCalculus hA).resM_id _
    have hcup : (K.cupFamily (groundFamily hA z)).app (𝟙 ⦋n⦌) = K.cup hn z := by
      rw [cupFamily_groundFamily K hn]; exact (weakCalculus hA).resM_id _
    have h₁ := congrArg₂ (weakCalculus hA).tenM (congrArg (weakCalculus hA).one hp) hcup
    have h₂ := congrArg₂ (weakCalculus hA).tenM hcap (congrArg (weakCalculus hA).one hp)
    have key : ∀ k, (weakCalculus hA).toSquareData.IsIso ((weakCalculus hA).comp _ _ k) :=
      h₁.symm ▸ h₂.symm ▸ K.snake hn z
    exact key (tgt_app_eq_src_app _ _ h (𝟙 _))
  snake' := by
    rintro n _ ⟨hn, z, rfl⟩ h
    refine (WeakCalculus.families_isIso_iff _ _).2 ?_
    have hp : ((groundHom hA).family (σ.family (groundFamily hA z))).pt (𝟙 ⦋n⦌) =
        (groundHom hA).ob (σ.ob (groundPoint hA z)) :=
      congrArg (fun x => (groundHom hA).ob (σ.ob x)) ((groundCalculus hA).res_id _)
    have hcap : (K.capFamily (groundFamily hA z)).app (𝟙 ⦋n⦌) = K.cap hn z := by
      rw [capFamily_groundFamily K hn]; exact (weakCalculus hA).resM_id _
    have hcup : (K.cupFamily (groundFamily hA z)).app (𝟙 ⦋n⦌) = K.cup hn z := by
      rw [cupFamily_groundFamily K hn]; exact (weakCalculus hA).resM_id _
    have h₁ := congrArg₂ (weakCalculus hA).tenM hcup (congrArg (weakCalculus hA).one hp)
    have h₂ := congrArg₂ (weakCalculus hA).tenM (congrArg (weakCalculus hA).one hp) hcap
    have key : ∀ k, (weakCalculus hA).toSquareData.IsIso ((weakCalculus hA).comp _ _ k) :=
      h₁.symm ▸ h₂.symm ▸ K.snake' hn z
    exact key (tgt_app_eq_src_app _ _ h (𝟙 _))
  comp_cap := by
    rintro _ _ t ⟨-, z, rfl⟩ ⟨-, z', rfl⟩ - ts tt h
    have hs : (groundCalculus hA).src (t.app (𝟙 ⦋0⦌)) = groundPoint hA z := by
      rw [t.src_app, show t.dom = groundFamily hA z from ts]
      exact (groundCalculus hA).res_id _
    have ht : (groundCalculus hA).tgt (t.app (𝟙 ⦋0⦌)) = groundPoint hA z' := by
      rw [t.tgt_app, show t.cod = groundFamily hA z' from tt]
      exact (groundCalculus hA).res_id _
    have hcap : (K.capFamily (groundFamily hA z')).app (𝟙 ⦋0⦌) = K.cap (Nat.zero_le 1) z' := by
      rw [capFamily_groundFamily K (Nat.zero_le 1)]; exact (weakCalculus hA).resM_id _
    refine WeakCalculus.FamilyHom.ext_id ?_ ?_ ?_
    · change ((groundHom hA).family t.dom).tensor ((groundHom hA).family (σ.family t.dom)) =
        (K.capFamily (groundFamily hA z)).dom
      rw [show t.dom = groundFamily hA z from ts, capFamily_groundFamily K (Nat.zero_le 1),
        groundFamily, σ.family_of, (groundHom hA).family_of, (groundHom hA).family_of,
        WeakCalculus.Family.tensor_of]
      exact (congrArg WeakCalculus.Family.of (K.src_cap (Nat.zero_le 1) z)).symm
    · change (K.capFamily (groundFamily hA z')).cod = (K.capFamily (groundFamily hA z)).cod
      rw [capFamily_groundFamily K (Nat.zero_le 1), capFamily_groundFamily K (Nat.zero_le 1)]
      exact congrArg WeakCalculus.Family.of
        ((K.tgt_cap (Nat.zero_le 1) z').trans (K.tgt_cap (Nat.zero_le 1) z).symm)
    · rw [capFamily_groundFamily K (Nat.zero_le 1) z]
      have k := tgt_app_eq_src_app _ _ h (𝟙 ⦋0⦌)
      refine ((weakCalculus hA).toSquareData.comp_congr rfl hcap k).trans
        ((K.comp_cap z z' (t.app (𝟙 ⦋0⦌)) hs ht ?_).trans ((weakCalculus hA).resM_id _).symm)
      rw [hcap] at k
      exact k

/-- A map keeping caps and commuting with the maps of the grounds is a map of reversals. -/
theorem isMap_reversal {σ' : (groundCalculus hB).Hom (groundCalculus hB)} (K' : PointPairs σ')
    (φ : A ⟶ B)
    (hσ : ∀ {n : ℕ} (x : (gammaGround hA).base.Ob n),
      (gammaGroundMap hA hB φ).base.ob (σ.families.ob x) =
        σ'.families.ob ((gammaGroundMap hA hB φ).base.ob x))
    (hcap : ∀ {a : ℕ} (ha : a ≤ 1) (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) a),
      (weakCalculusMap hA hB φ).mor (K.cap ha z) =
        K'.cap ha (mapPoint (φ.app ((1 : ℕ) : SegalGamma)) z)) :
    K.reversal.IsMap K'.reversal (gammaGroundMap hA hB φ) where
  isPoint := by
    rintro n _ ⟨hn, z, rfl⟩
    exact ⟨hn, _, (family_groundFamily hA hB φ z).symm⟩
  ob_σ x := hσ x
  mor_cap := by
    rintro n _ ⟨hn, z, rfl⟩
    change (weakCalculusMap hA hB φ).familyHom (K.capFamily (groundFamily hA z)) =
      K'.capFamily ((groundCalculusMap hA hB φ).family (groundFamily hA z))
    rw [family_groundFamily hA hB φ z, capFamily_groundFamily K hn,
      capFamily_groundFamily K' hn, familyHom_of, hcap]

end PointPairs

end HigherCat.GammaFibred
