import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.UnitComposite
import Canon.HigherCat.Duals.Witnesses.PicardConverse

/-!
# Points and chains of the ground calculus

For a Segal diagram `A` over Segal's category, a point of the level `(n, 0)` of `A ⟨1⟩` gives a
chain of length `n` of the ground calculus and a family of such chains, strictly compatibly with
restrictions and with maps of diagrams.  Two points are joined by a path of families exactly when
they lie in one path component, and every family is joined to a point, that of its total.  So a
point of the level `(1, 0)` lies in the component of a degenerate one exactly when its family is
joined by a path to a degenerate family.

## Main definitions and results

* `HigherCat.GammaFibred.groundPoint`, `HigherCat.GammaFibred.groundFamily`, with
  `res_groundPoint`, `restrict_groundFamily`, `groundCalculusMap_ob_groundPoint`,
  `family_groundFamily`
* `HigherCat.GammaFibred.exists_path_groundFamily_iff`,
  `HigherCat.GammaFibred.exists_groundFamily_path`
* `HigherCat.GammaFibred.isFreeDegenerate_iff`,
  `HigherCat.GammaFibred.isFreeDegenerate_mapPoint_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita Bridge

variable {A B : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B) {n m : ℕ}

/-- The chain of a point. -/
noncomputable def groundPoint (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (groundCalculus hA).Ob n :=
  (Fam.single (P := hoFunctor (isSegalDiagram_ground hA)) (n := op ⦋n⦌)
    (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋n⦌))))

/-- The point of the total of a chain. -/
noncomputable def totalPoint (x : (groundCalculus hA).Ob n) :
    levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n :=
  (Fam.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) x :
    HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋n⦌))).point

/-- The point under a map of the ground diagram at `⟨1⟩` is the one under the operator. -/
theorem ground_resMap_apply (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    ((resMap (ground A) θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) z = levelMap θ z := by
  rw [resMap_eq]
  rfl

/-- The restriction of the chain of a point is the chain of its image. -/
theorem res_groundPoint (θ : ⦋m⦌ ⟶ ⦋n⦌) (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (groundCalculus hA).res θ (groundPoint hA z) = groundPoint hA (levelMap θ z) :=
  Fam.ext' rfl fun _ => congrArg HoPoint.mk (ground_resMap_apply θ z)

/-- The map of ground calculi sends the chain of a point to the chain of its image. -/
theorem groundCalculusMap_ob_groundPoint (φ : A ⟶ B)
    (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (groundCalculusMap hA hB φ).ob (groundPoint hA z) =
      groundPoint hB (mapPoint (φ.app ((1 : ℕ) : SegalGamma)) z) :=
  rfl

/-- An arrow of ground chains joins two chains exactly when the points of their totals lie in one
path component. -/
theorem exists_mor_ground_iff (x y : (groundCalculus hA).Ob n) :
    (∃ f, (groundCalculus hA).src f = x ∧ (groundCalculus hA).tgt f = y) ↔
      SSet.π₀.mk (totalPoint hA x) = SSet.π₀.mk (totalPoint hA y) := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    exact HoArrow.π₀_mk_src_eq_π₀_mk_tgt (fun a => ⟨a, rfl⟩) (HoPoint.arrow f.hom)
  · intro h
    obtain ⟨v⟩ := HoPoint.nonempty_iso_of_π₀_eq
      (p := Fam.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) x)
      (q := Fam.total (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) y) h
    exact ⟨⟨x, y, v.hom⟩, rfl, rfl⟩

/-- The total of the chain of a point lies in its component. -/
theorem π₀_totalPoint_groundPoint (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    SSet.π₀.mk (totalPoint hA (groundPoint hA z)) = SSet.π₀.mk z := by
  obtain ⟨i⟩ := Fam.nonempty_total_single_iso
    (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) (n := op ⦋n⦌)
    (⟨z⟩ : HoPoint ((isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋n⦌)))
  exact HoArrow.π₀_mk_src_eq_π₀_mk_tgt (fun a => ⟨a, rfl⟩) (HoPoint.arrow i.hom)

/-- The total of a restriction lies in the component of the image of the total. -/
theorem π₀_totalPoint_res (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (groundCalculus hA).Ob n) :
    SSet.π₀.mk (totalPoint hA ((groundCalculus hA).res θ x)) =
      SSet.π₀.mk (levelMap θ (totalPoint hA x)) := by
  have h := HoArrow.π₀_mk_src_eq_π₀_mk_tgt (fun a => ⟨a, rfl⟩) (HoPoint.arrow
    (Fam.resIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)) θ.op x))
  exact h.symm.trans (congrArg SSet.π₀.mk (ground_resMap_apply θ (totalPoint hA x)))

/-- The family of a point. -/
noncomputable def groundFamily (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    WeakCalculus.Family (groundCalculus hA) n :=
  WeakCalculus.Family.of (groundPoint hA z)

/-- The restriction of the family of a point is the family of its image. -/
theorem restrict_groundFamily (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (groundFamily hA z).restrict θ = groundFamily hA (levelMap θ z) :=
  (WeakCalculus.Family.restrict_of θ _).trans
    (congrArg WeakCalculus.Family.of (res_groundPoint hA θ z))

/-- The map of ground calculi sends the family of a point to the family of its image. -/
theorem family_groundFamily (φ : A ⟶ B) (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (groundCalculusMap hA hB φ).family (groundFamily hA z) =
      groundFamily hB (mapPoint (φ.app ((1 : ℕ) : SegalGamma)) z) :=
  ((groundCalculusMap hA hB φ).family_of _).trans
    (congrArg WeakCalculus.Family.of (groundCalculusMap_ob_groundPoint hA hB φ z))

/-- The chain of a family at an operator lies over the image of the chain at the identity. -/
theorem π₀_totalPoint_pt (x : WeakCalculus.Family (groundCalculus hA) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.π₀.mk (totalPoint hA (x.pt θ)) =
      SSet.π₀.mk (levelMap θ (totalPoint hA (x.pt (𝟙 _)))) :=
  (((exists_mor_ground_iff hA _ _).1 ⟨x.cmp θ (𝟙 _), x.src_cmp _ _,
    (x.tgt_cmp _ _).trans (congrArg x.pt (Category.comp_id θ))⟩).symm).trans
    (π₀_totalPoint_res hA θ _)

/-- The chain at the identity of the family of a point lies over that point. -/
theorem π₀_totalPoint_groundFamily (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    SSet.π₀.mk (totalPoint hA ((groundFamily hA z).pt (𝟙 _))) = SSet.π₀.mk z := by
  change SSet.π₀.mk (totalPoint hA ((groundCalculus hA).res (𝟙 _) (groundPoint hA z))) = _
  rw [(groundCalculus hA).res_id, π₀_totalPoint_groundPoint]

/-- A path of families joins two families exactly when the totals of their chains at the identity
lie in one path component. -/
theorem exists_path_family_iff (x y : WeakCalculus.Family (groundCalculus hA) n) :
    (∃ p : WeakCalculus.FamilyHom (groundCalculus hA) n, p.IsPath ∧ p.dom = x ∧ p.cod = y) ↔
      SSet.π₀.mk (totalPoint hA (x.pt (𝟙 _))) = SSet.π₀.mk (totalPoint hA (y.pt (𝟙 _))) := by
  rw [← exists_mor_ground_iff]
  constructor
  · rintro ⟨p, -, rfl, rfl⟩
    exact ⟨p.app (𝟙 _), p.src_app _, p.tgt_app _⟩
  · rintro ⟨f, hs, ht⟩
    obtain ⟨p, hd, hc, -⟩ := WeakCalculus.FamilyHom.exists_of_app_id x y f hs ht
    exact ⟨p, trivial, hd, hc⟩

/-- A path joins the families of two points exactly when they lie in one path component. -/
theorem exists_path_groundFamily_iff (z z' : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (∃ p : WeakCalculus.FamilyHom (groundCalculus hA) n,
        p.IsPath ∧ p.dom = groundFamily hA z ∧ p.cod = groundFamily hA z') ↔
      SSet.π₀.mk z = SSet.π₀.mk z' := by
  rw [exists_path_family_iff, π₀_totalPoint_groundFamily, π₀_totalPoint_groundFamily]

/-- A path joins the family of a point to every family. -/
theorem exists_groundFamily_path (x : WeakCalculus.Family (groundCalculus hA) n) :
    ∃ (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n)
      (p : WeakCalculus.FamilyHom (groundCalculus hA) n),
      p.IsPath ∧ p.dom = groundFamily hA z ∧ p.cod = x :=
  ⟨_, (exists_path_family_iff hA _ x).2
    (π₀_totalPoint_groundFamily hA (totalPoint hA (x.pt (𝟙 _))))⟩

/-- A point lies in the component of a degenerate one exactly when its family is joined by a path
to a degenerate family. -/
theorem isFreeDegenerate_iff (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 1) :
    IsFreeDegenerate z ↔ ∃ (y : WeakCalculus.Family (groundCalculus hA) 0)
      (k : WeakCalculus.FamilyHom (groundCalculus hA) 1),
      k.IsPath ∧ k.dom = groundFamily hA z ∧ k.cod = (groundCalculus hA).families.deg 1 y := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk, hd, hc⟩ := (exists_path_groundFamily_iff hA z (pointSimplex 1 w)).2 hw
    exact ⟨groundFamily hA w, k, hk, hd,
      hc.trans (restrict_groundFamily hA (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) w).symm⟩
  · rintro ⟨y, k, hk, hd, hc⟩
    have h := (exists_path_family_iff hA _ _).1 ⟨k, hk, hd, hc⟩
    change _ = SSet.π₀.mk (totalPoint hA (y.pt (𝟙 _ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) at h
    rw [π₀_totalPoint_groundFamily, Category.id_comp, π₀_totalPoint_pt] at h
    exact ⟨totalPoint hA (y.pt (𝟙 _)), h⟩

/-- The image of a point lies in the component of a degenerate one exactly when the image of its
family is joined by a path to a degenerate family. -/
theorem isFreeDegenerate_mapPoint_iff (φ : A ⟶ B)
    (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 1) :
    IsFreeDegenerate (mapPoint (φ.app ((1 : ℕ) : SegalGamma)) z) ↔
      ∃ (y : WeakCalculus.Family (groundCalculus hB) 0)
        (k : WeakCalculus.FamilyHom (groundCalculus hB) 1),
        k.IsPath ∧ k.dom = (groundCalculusMap hA hB φ).family (groundFamily hA z) ∧
          k.cod = (groundCalculus hB).families.deg 1 y := by
  rw [family_groundFamily hA hB φ z]
  exact isFreeDegenerate_iff hB _

end HigherCat.GammaFibred
