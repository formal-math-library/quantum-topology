import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsPoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsZigzag

/-!
# Every algebra is an adjoint in the plane of duals

The four strands of a 4-simplex present an adjunction between an algebra and its reversal, as
soon as the snakes beside a straight strand are composite: the cup between the middle strands is
the unit, the caps on the first and on the last pair are counits, and each gives an invertible
zigzag with the unit.

## Main results

* `HigherCat.Bridge.hasAdjointCells_moritaPlane_of_composite`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open DualsShapes

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) (f : ZeroAlgebra S n)

/-- The simplex of four strands. -/
noncomputable def strandSimplex (o : Bool) : levelPoint (moritaPlane S n) 4 :=
  planePoint hn hgood f (strands o) (isValid_strands o)

variable {f} {a : ℕ} {o : Bool}

/-- The faces of the simplex of four strands are strands. -/
theorem levelMap_strandSimplex (θ : ⦋a⦌ ⟶ ⦋4⦌) (π : Fin 4 → Option (Fin a))
    (h : (fun t : Fin 4 => (some (bif o then t else t.rev) : Option (Fin 4)).bind
      (Canon.SegalGamma.ofSimplexHom θ).toFun) = π) :
    levelMap θ (strandSimplex hn hgood f o) =
      planePoint hn hgood f (strandsOf π) (isValid_strandsOf π) := by
  subst h
  exact levelMap_planePoint hn hgood (isValid_strands o) (isValid_strandsOf _) θ
    (strandsPush _ θ)

/-- The source of a pushed curve is the image of the source. -/
theorem levelMap_source_planeEdge {a' : ℕ} {C : PlaneCurve a ⦋1⦌} (hC : C.IsValid)
    {C' : PlaneCurve a' ⦋1⦌} (hC' : C'.IsValid) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (R : Canon.Planar.Curve.Restricts C' C (𝟙 _) (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ)) :
    levelMap θ (edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC)) =
      edgeSource ((moritaPlane S n) _⦋a'⦌) (planeEdge hn hgood f C' hC') :=
  ((edgeSource_map ((moritaPlane S n).map θ.op) _).symm.trans
    (congrArg (edgeSource _) (map_planeEdge hn hgood hC hC' θ R)))

/-- The target of a pushed curve is the image of the target. -/
theorem levelMap_target_planeEdge {a' : ℕ} {C : PlaneCurve a ⦋1⦌} (hC : C.IsValid)
    {C' : PlaneCurve a' ⦋1⦌} (hC' : C'.IsValid) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (R : Canon.Planar.Curve.Restricts C' C (𝟙 _) (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ)) :
    levelMap θ (edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC)) =
      edgeTarget ((moritaPlane S n) _⦋a'⦌) (planeEdge hn hgood f C' hC') :=
  ((edgeTarget_map ((moritaPlane S n).map θ.op) _).symm.trans
    (congrArg (edgeTarget _) (map_planeEdge hn hgood hC hC' θ R)))

/-- Points of curves tagged by the base point are isomorphic. -/
theorem nonempty_iso_of_empty {C D : PlaneCurve a ⦋0⦌} (hC : C.IsValid) (hD : D.IsValid)
    (hc : ∀ t, (C.visit t).tag.toFun 0 = none) (hd : ∀ t, (D.visit t).tag.toFun 0 = none) :
    Nonempty ((⟨planePoint hn hgood f C hC⟩ : HoPoint ((isPinned_moritaPlane S hn hgood).segal a)) ≅
      ⟨planePoint hn hgood f D hD⟩) :=
  HoPoint.nonempty_iso_of_π₀_eq ((π₀_planePoint_of_deletes hn hgood hC
    (Canon.Planar.Curve.isValid_empty _) (emptyDeletes C hc)).trans
      (π₀_planePoint_of_deletes hn hgood hD (Canon.Planar.Curve.isValid_empty _)
        (emptyDeletes D hd)).symm)

/-- The straight side of a zigzag gives an invertible cell. -/
theorem isIso_planeHom_straightSide (o : Bool) (x z : Option (Fin a))
    {p q : levelPoint (moritaPlane S n) a}
    {hp : edgeSource ((moritaPlane S n) _⦋a⦌)
      (planeEdge hn hgood f (straightSide o x z) (isValid_straightSide o x z)) = p}
    {hq : edgeTarget ((moritaPlane S n) _⦋a⦌)
      (planeEdge hn hgood f (straightSide o x z) (isValid_straightSide o x z)) = q} :
    IsIso (planeHom hn hgood (isValid_straightSide o x z) hp hq) :=
  isIso_planeHom_of_deletes hn hgood (isValid_straightSide o x z)
    ⟨id, strictMono_id, fun _ => rfl, fun s h => absurd rfl (h s)⟩ (isValid_outer o x z)
    (straightSideDegenerate o x z)

variable (f)

/-- The condition that the two snakes beside a straight strand are composite. -/
def HasCompositeZigzags : Prop :=
  ∀ o : Bool, (planeFamily hn (zigzag o (some (0 : Fin 1)) none)
    (isValid_zigzag o _ _) f).IsRelativeTensorComposite

variable {f} (hzig : HasCompositeZigzags hn f)

include hzig in
/-- The halves of a zigzag compose to an invertible cell. -/
theorem isIso_planeHom_zigzag (o : Bool) {x y z : levelPoint (moritaPlane S n) 1}
    {hx : edgeSource ((moritaPlane S n) _⦋1⦌) (planeEdge hn hgood f
      (cupSide o (some (0 : Fin 1)) (some 0) none) (isValid_cupSide _ _ _ _)) = x}
    {hy : edgeTarget ((moritaPlane S n) _⦋1⦌) (planeEdge hn hgood f
      (cupSide o (some (0 : Fin 1)) (some 0) none) (isValid_cupSide _ _ _ _)) = y}
    {hy' : edgeSource ((moritaPlane S n) _⦋1⦌) (planeEdge hn hgood f
      (capSide o (some (0 : Fin 1)) (some 0) none) (isValid_capSide _ _ _ _)) = y}
    {hz : edgeTarget ((moritaPlane S n) _⦋1⦌) (planeEdge hn hgood f
      (capSide o (some (0 : Fin 1)) (some 0) none) (isValid_capSide _ _ _ _)) = z} :
    IsIso (planeHom hn hgood (isValid_cupSide o (some (0 : Fin 1)) (some 0) none) hx hy ≫
      planeHom hn hgood (isValid_capSide o (some (0 : Fin 1)) (some 0) none) hy' hz) := by
  obtain ⟨hx', hz', e⟩ := planeHom_comp hn hgood (zigzag o (some (0 : Fin 1)) none)
    (isValid_zigzag o _ _) (hzig o) (isValid_straightSide o (some (0 : Fin 1)) none)
    (zigzagFirst o _ _) (zigzagSecond o _ _) (zigzagLong o _ _) (hx := hx) (hy := hy) (hy' := hy')
    (hz := hz)
  rw [e]
  exact isIso_planeHom_straightSide hn hgood o _ _

/-- The edge of the simplex of four strands from the step `t₀` has the class of the straight or
the reversed curve of its strand. -/
theorem π₀_edge_strandSimplex (o : Bool) (θ : ⦋1⦌ ⟶ ⦋4⦌) (t₀ : Fin 4)
    (h : (fun t : Fin 4 => (some (bif o then t else t.rev) : Option (Fin 4)).bind
      (Canon.SegalGamma.ofSimplexHom θ).toFun) =
        fun t => if t = t₀ then some (0 : Fin 1) else none)
    {C : PlaneCurve 1 ⦋0⦌} (hC : C.IsValid)
    (e : (bif (t₀ : ℕ) % 2 == 0 then Canon.Planar.Curve.straight (tag (some (0 : Fin 1)))
      else Canon.Planar.Curve.reversed (tag (some (0 : Fin 1)))) = C) :
    SSet.π₀.mk (levelMap θ (strandSimplex hn hgood f o)) =
      SSet.π₀.mk (planePoint hn hgood f C hC) := by
  rw [levelMap_strandSimplex hn hgood θ _ h]
  refine π₀_planePoint_of_deletes hn hgood _ hC ?_
  have P := strandDeletes (fun t => if t = t₀ then some (0 : Fin 1) else none) t₀
    fun t ht => if_neg ht
  simp only [if_true] at P
  exact e ▸ P

include hzig in
/-- The simplex of four strands presents an adjunction. -/
theorem isAdjunctionCell_strandSimplex (o : Bool) :
    AdmitsAdjoints.IsAdjunctionCell (moritaPlane S n) (strandSimplex hn hgood f o) := by
  let hW := isPinned_moritaPlane S hn hgood
  let ω := strandSimplex hn hgood f o
  let W₁ := (moritaPlane S n) _⦋1⦌
  let midCup := cupSide true (none : Option (Fin 1)) (some 0) none
  have hmid : midCup.IsValid := isValid_cupSide _ _ _ _
  have emid : ∀ q, cupSide q (none : Option (Fin 1)) (some 0) none = midCup := by
    intro q; cases q <;> rfl
  -- targets of cups and sources of caps between faces of the simplex
  have top : ∀ (a : ℕ) (q : Bool) (x y z : Option (Fin a)) (θ : ⦋a⦌ ⟶ ⦋4⦌),
      (fun t : Fin 4 => (some (bif o then t else t.rev) : Option (Fin 4)).bind
        (Canon.SegalGamma.ofSimplexHom θ).toFun) = cupTags q x y z →
      edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f (cupSide q x y z)
        (isValid_cupSide q x y z)) = levelMap θ ω := fun a q x y z θ h =>
    (planeEdge_end hn hgood _ _ _ (cupTarget q x y z)).trans
      (levelMap_strandSimplex hn hgood θ _ h).symm
  have bottom : ∀ (a : ℕ) (q : Bool) (x y z : Option (Fin a)) (θ : ⦋a⦌ ⟶ ⦋4⦌),
      (fun t : Fin 4 => (some (bif o then t else t.rev) : Option (Fin 4)).bind
        (Canon.SegalGamma.ofSimplexHom θ).toFun) = capTags q x y z →
      edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f (capSide q x y z)
        (isValid_capSide q x y z)) = levelMap θ ω := fun a q x y z θ h =>
    (planeEdge_end hn hgood _ _ _ (capSource q x y z)).trans
      (levelMap_strandSimplex hn hgood θ _ h).symm
  -- isomorphisms with the degenerate edges
  let x₀ := edgeSource W₁ (planeEdge hn hgood f midCup hmid)
  obtain ⟨K⟩ : Nonempty ((⟨edgeOf _ ω 1 1⟩ : HoPoint (hW.segal 1)) ≅ ⟨x₀⟩) := by
    rw [show edgeOf _ ω 1 1 = _ from levelMap_strandSimplex hn hgood _ (fun _ => none)
        (by cases o <;> decide),
      show x₀ = _ from planeEdge_end hn hgood hmid (isValid_outer true none none) _
        (cupSource true none (some 0) none)]
    exact nonempty_iso_of_empty hn hgood _ _ (fun _ => rfl) fun t => by fin_cases t <;> rfl
  have lam : ∀ q : Bool, Nonempty ((⟨edgeTarget W₁ (planeEdge hn hgood f
      (capSide q (some (0 : Fin 1)) none none) (isValid_capSide _ _ _ _))⟩ :
        HoPoint (hW.segal 1)) ≅ ⟨edgeOf _ ω 2 2⟩) := by
    intro q
    rw [show edgeOf _ ω 2 2 = _ from levelMap_strandSimplex hn hgood _ (fun _ => none)
        (by cases o <;> decide),
      show edgeTarget W₁ (planeEdge hn hgood f (capSide q (some (0 : Fin 1)) none none)
        (isValid_capSide _ _ _ _)) = _ from planeEdge_end hn hgood _
          (isValid_outer q none none) _ (capTarget q (some 0) none none)]
    exact nonempty_iso_of_empty hn hgood _ _ (fun t => by cases q <;> fin_cases t <;> rfl)
      fun _ => rfl
  obtain ⟨Λ⟩ := lam o
  obtain ⟨Λ'⟩ := lam (!o)
  -- the unit and the two counits
  have h₁₃ : edgeTarget W₁ (planeEdge hn hgood f midCup hmid) = edgeOf _ ω 1 3 :=
    top 1 true none (some 0) none _ (by cases o <;> decide)
  let η : hW.Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3) :=
    (K.hom : hW.Cell _ x₀) ≫ planeHom hn hgood hmid rfl h₁₃
  have h₀₂ : edgeSource W₁ (planeEdge hn hgood f (capSide o (some (0 : Fin 1)) none none)
      (isValid_capSide _ _ _ _)) = edgeOf _ ω 0 2 :=
    bottom 1 o _ _ _ _ (by cases o <;> decide)
  have h₂₄ : edgeSource W₁ (planeEdge hn hgood f (capSide (!o) (some (0 : Fin 1)) none none)
      (isValid_capSide _ _ _ _)) = edgeOf _ ω 2 4 :=
    bottom 1 (!o) _ _ _ _ (by cases o <;> decide)
  let ε : hW.Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2) :=
    planeHom hn hgood (isValid_capSide o (some (0 : Fin 1)) none none) h₀₂ rfl ≫
      (Λ.hom : hW.Cell _ _)
  let ε' : hW.Cell (edgeOf _ ω 2 4) (edgeOf _ ω 2 2) :=
    planeHom hn hgood (isValid_capSide (!o) (some (0 : Fin 1)) none none) h₂₄ rfl ≫
      (Λ'.hom : hW.Cell _ _)
  obtain ⟨⟨κ, κ'⟩⟩ : Nonempty (hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω) ×
        hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)) := by
    rw [levelMap_strandSimplex hn hgood (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) (fun _ => none)
        (by cases o <;> decide),
      levelMap_strandSimplex hn hgood (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) (fun _ => none)
        (by cases o <;> decide)]
    exact ⟨𝟙 _, 𝟙 _⟩
  refine hW.isAdjunctionCell_of_isIso_zigzags η ε ε' κ ?_ ?_ ?_ ?_
  · refine HoPoint.nonempty_iso_of_π₀_eq ?_
    cases o
    · exact (π₀_edge_strandSimplex hn hgood false _ 2 (by decide)
        (Canon.Planar.Curve.isValid_straight _) rfl).trans
        (π₀_edge_strandSimplex hn hgood false _ 0 (by decide) _ rfl).symm
    · exact (π₀_edge_strandSimplex hn hgood true _ 1 (by decide)
        (Canon.Planar.Curve.isValid_reversed _) rfl).trans
        (π₀_edge_strandSimplex hn hgood true _ 3 (by decide) _ rfl).symm
  · refine HoPoint.nonempty_iso_of_π₀_eq ?_
    cases o
    · exact (π₀_edge_strandSimplex hn hgood false _ 3 (by decide)
        (Canon.Planar.Curve.isValid_reversed _) rfl).trans
        (π₀_edge_strandSimplex hn hgood false _ 1 (by decide) _ rfl).symm
    · exact (π₀_edge_strandSimplex hn hgood true _ 0 (by decide)
        (Canon.Planar.Curve.isValid_straight _) rfl).trans
        (π₀_edge_strandSimplex hn hgood true _ 2 (by decide) _ rfl).symm
  · -- the zigzag of the counit on the first copies
    have hC := isValid_cupSide o (some (0 : Fin 2)) (some 1) none
    have hA := isValid_capSide o (some (0 : Fin 2)) (some 1) none
    let w := planeHom hn hgood hC rfl (show _ = triangleOf _ ω 0 1 3 from
      top 2 o _ _ _ _ (by cases o <;> decide))
    let w' := planeHom hn hgood hA (show _ = triangleOf _ ω 0 2 3 from
      bottom 2 o _ _ _ _ (by cases o <;> decide)) rfl
    have R₂ := cupPush (o := o) (x := some (0 : Fin 2)) (y := some 1) (z := none)
      (θ := SimplexCategory.δ (2 : Fin 3)) (x' := some 0) (y' := none) (z' := none)
      (by decide) (by decide) rfl
    have R₀ := cupPush (o := o) (x := some (0 : Fin 2)) (y := some 1) (z := none)
      (θ := SimplexCategory.δ (0 : Fin 3)) (x' := none) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    have R₁ := cupPush (o := o) (x := some (0 : Fin 2)) (y := some 1) (z := none)
      (θ := SimplexCategory.δ (1 : Fin 3)) (x' := some 0) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    have R₂' := capPush (o := o) (x := some (0 : Fin 2)) (y := some 1) (z := none)
      (θ := SimplexCategory.δ (2 : Fin 3)) (x' := some 0) (y' := none) (z' := none)
      (by decide) (by decide) rfl
    have R₀' := capPush (o := o) (x := some (0 : Fin 2)) (y := some 1) (z := none)
      (θ := SimplexCategory.δ (0 : Fin 3)) (x' := none) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    have R₁' := capPush (o := o) (x := some (0 : Fin 2)) (y := some 1) (z := none)
      (θ := SimplexCategory.δ (1 : Fin 3)) (x' := some 0) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    rw [emid o] at R₀
    let hW₁ : ∀ (x y : Option (Fin 1)) q, (cupSide q x y none).IsValid := fun x y q =>
      isValid_cupSide q x y none
    let α : hW.Cell (edgeSource W₁ (planeEdge hn hgood f (cupSide o (some (0 : Fin 1)) none none)
        (hW₁ (some 0) none o))) (edgeOf _ ω 0 1) :=
      planeHom hn hgood (hW₁ (some 0) none o) rfl (top 1 o _ _ _ _ (by cases o <;> decide))
    have : IsIso α := isIso_planeHom_of_deletes hn hgood (isValid_straightSide o _ _)
      (cupDeletes o _ _) (isValid_outer o _ _) (straightSideDegenerate o _ _)
    have hu := hW.exists_hcomp_eq_comp_face (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 0)
      (j' := 1) (k' := 3) (by decide) (by decide) (by decide) (by decide)
      (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₂)
      (levelMap_source_planeEdge hn hgood hC hmid _ R₀)
      (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₁) w (inv α) K.hom
    let u₁ := planeHom hn hgood (isValid_cupSide o (some (0 : Fin 1)) (some 0) none) rfl
      (show _ = edgeOf _ ω 0 3 from top 1 o _ _ _ _ (by cases o <;> decide))
    have f₂ : hW.face _ (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₂)
        (IsPinned.levelMap_δ_two ω 0 1 3) w = α := face_planeHom hn hgood _ _ R₂ _ _ _ _
    have f₀ : hW.face _ (levelMap_source_planeEdge hn hgood hC hmid _ R₀)
        (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) w =
        planeHom hn hgood hmid rfl h₁₃ := face_planeHom hn hgood _ _ R₀ _ _ _ _
    have f₁ : hW.face _ (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₁)
        (IsPinned.levelMap_δ_one ω (by decide) (by decide)) w = u₁ :=
      face_planeHom hn hgood _ _ R₁ _ _ _ _
    rw [f₂, f₀, f₁, IsIso.inv_hom_id] at hu
    let β : hW.Cell (edgeOf _ ω 2 3) (edgeTarget W₁ (planeEdge hn hgood f
        (capSide o none (some (0 : Fin 1)) none) (isValid_capSide _ _ _ _))) :=
      planeHom hn hgood (isValid_capSide o none (some (0 : Fin 1)) none)
        (bottom 1 o _ _ _ _ (by cases o <;> decide)) rfl
    have : IsIso β := isIso_planeHom_of_deletes hn hgood (isValid_straightSide o _ _)
      (capDeletes o _ _) (isValid_outer o _ _) (straightSideDegenerate o _ _)
    have hv := hW.exists_hcomp_eq_face_comp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2)
      (j' := 2) (k' := 3) (by decide) (by decide) (by decide) (by decide)
      (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₂')
      (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₀')
      (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₁') w' Λ.hom (inv β)
    let v₁ := planeHom hn hgood (isValid_capSide o (some (0 : Fin 1)) (some 0) none)
      (show _ = edgeOf _ ω 0 3 from bottom 1 o _ _ _ _ (by cases o <;> decide)) rfl
    have g₂ : hW.face _ (IsPinned.levelMap_δ_two ω 0 2 3)
        (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₂') w' =
        planeHom hn hgood (isValid_capSide o (some (0 : Fin 1)) none none) h₀₂ rfl :=
      face_planeHom hn hgood _ _ R₂' _ _ _ _
    have g₀ : hW.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide))
        (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₀') w' = β :=
      face_planeHom hn hgood _ _ R₀' _ _ _ _
    have g₁ : hW.face _ (IsPinned.levelMap_δ_one ω (by decide) (by decide))
        (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₁') w' = v₁ :=
      face_planeHom hn hgood _ _ R₁' _ _ _ _
    rw [g₂, g₀, g₁, IsIso.hom_inv_id] at hv
    obtain ⟨γ, hγ, e⟩ := hu
    obtain ⟨γ', hγ', e'⟩ := hv
    show IsIso (_ ≫ _)
    rw [e, e']
    have hmid' : IsIso (u₁ ≫ v₁) := isIso_planeHom_zigzag hn hgood hzig o
    rw [show (γ ≫ u₁) ≫ v₁ ≫ γ' = γ ≫ (u₁ ≫ v₁) ≫ γ' by simp only [Category.assoc]]
    infer_instance
  · -- the zigzag of the counit on the second copies
    have hC := isValid_cupSide (!o) (some (1 : Fin 2)) (some 0) none
    have hA := isValid_capSide (!o) (some (1 : Fin 2)) (some 0) none
    let w := planeHom hn hgood hC rfl (show _ = triangleOf _ ω 1 3 4 from
      top 2 (!o) _ _ _ _ (by cases o <;> decide))
    let w' := planeHom hn hgood hA (show _ = triangleOf _ ω 1 2 4 from
      bottom 2 (!o) _ _ _ _ (by cases o <;> decide)) rfl
    have R₂ := cupPush (o := !o) (x := some (1 : Fin 2)) (y := some 0) (z := none)
      (θ := SimplexCategory.δ (2 : Fin 3)) (x' := none) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    have R₀ := cupPush (o := !o) (x := some (1 : Fin 2)) (y := some 0) (z := none)
      (θ := SimplexCategory.δ (0 : Fin 3)) (x' := some 0) (y' := none) (z' := none)
      (by decide) (by decide) rfl
    have R₁ := cupPush (o := !o) (x := some (1 : Fin 2)) (y := some 0) (z := none)
      (θ := SimplexCategory.δ (1 : Fin 3)) (x' := some 0) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    have R₂' := capPush (o := !o) (x := some (1 : Fin 2)) (y := some 0) (z := none)
      (θ := SimplexCategory.δ (2 : Fin 3)) (x' := none) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    have R₀' := capPush (o := !o) (x := some (1 : Fin 2)) (y := some 0) (z := none)
      (θ := SimplexCategory.δ (0 : Fin 3)) (x' := some 0) (y' := none) (z' := none)
      (by decide) (by decide) rfl
    have R₁' := capPush (o := !o) (x := some (1 : Fin 2)) (y := some 0) (z := none)
      (θ := SimplexCategory.δ (1 : Fin 3)) (x' := some 0) (y' := some 0) (z' := none)
      (by decide) (by decide) rfl
    rw [emid (!o)] at R₂
    let α : hW.Cell (edgeSource W₁ (planeEdge hn hgood f
        (cupSide (!o) (some (0 : Fin 1)) none none) (isValid_cupSide _ _ _ _)))
        (edgeOf _ ω 3 4) :=
      planeHom hn hgood _ rfl (top 1 (!o) _ _ _ _ (by cases o <;> decide))
    have : IsIso α := isIso_planeHom_of_deletes hn hgood (isValid_straightSide (!o) _ _)
      (cupDeletes (!o) _ _) (isValid_outer (!o) _ _) (straightSideDegenerate (!o) _ _)
    let β : hW.Cell (edgeOf _ ω 1 2) (edgeTarget W₁ (planeEdge hn hgood f
        (capSide (!o) none (some (0 : Fin 1)) none) (isValid_capSide _ _ _ _))) :=
      planeHom hn hgood _ (bottom 1 (!o) _ _ _ _ (by cases o <;> decide)) rfl
    have : IsIso β := isIso_planeHom_of_deletes hn hgood (isValid_straightSide (!o) _ _)
      (capDeletes (!o) _ _) (isValid_outer (!o) _ _) (straightSideDegenerate (!o) _ _)
    let D : hW.Cell (edgeOf _ ω 3 3) (edgeOf _ ω 1 1) := hW.degenerateCell 3 1 κ
    have : IsIso D := ⟨hW.degenerateCell 1 3 κ', hW.degenerateCell_comp 3 1 κ κ',
      hW.degenerateCell_comp 1 3 κ' κ⟩
    let K' : hW.Cell (edgeOf _ ω 3 3) x₀ := D ≫ K.hom
    have : IsIso K' := IsIso.comp_isIso' inferInstance K.isIso_hom
    have hu := hW.exists_hcomp_eq_comp_face (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1)
      (j' := 3) (k' := 4) (by decide) (by decide) (by decide) (by decide)
      (levelMap_source_planeEdge hn hgood hC hmid _ R₂)
      (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₀)
      (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₁) w K' (inv α)
    let u₁ := planeHom hn hgood (isValid_cupSide (!o) (some (0 : Fin 1)) (some 0) none) rfl
      (show _ = edgeOf _ ω 1 4 from top 1 (!o) _ _ _ _ (by cases o <;> decide))
    have f₂ : hW.face _ (levelMap_source_planeEdge hn hgood hC hmid _ R₂)
        (IsPinned.levelMap_δ_two ω 1 3 4) w =
        planeHom hn hgood hmid rfl h₁₃ := face_planeHom hn hgood _ _ R₂ _ _ _ _
    have f₀ : hW.face _ (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₀)
        (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) w = α :=
      face_planeHom hn hgood _ _ R₀ _ _ _ _
    have f₁ : hW.face _ (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₁)
        (IsPinned.levelMap_δ_one ω (by decide) (by decide)) w = u₁ :=
      face_planeHom hn hgood _ _ R₁ _ _ _ _
    rw [f₂, f₀, f₁, IsIso.inv_hom_id] at hu
    have hv := hW.exists_hcomp_eq_face_comp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1)
      (j' := 2) (k' := 2) (by decide) (by decide) (by decide) (by decide)
      (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₂')
      (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₀')
      (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₁') w' (inv β) Λ'.hom
    let v₁ := planeHom hn hgood (isValid_capSide (!o) (some (0 : Fin 1)) (some 0) none)
      (show _ = edgeOf _ ω 1 4 from bottom 1 (!o) _ _ _ _ (by cases o <;> decide)) rfl
    have g₂ : hW.face _ (IsPinned.levelMap_δ_two ω 1 2 4)
        (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₂') w' = β :=
      face_planeHom hn hgood _ _ R₂' _ _ _ _
    have g₀ : hW.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide))
        (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₀') w' =
        planeHom hn hgood (isValid_capSide (!o) (some (0 : Fin 1)) none none) h₂₄ rfl :=
      face_planeHom hn hgood _ _ R₀' _ _ _ _
    have g₁ : hW.face _ (IsPinned.levelMap_δ_one ω (by decide) (by decide))
        (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₁') w' = v₁ :=
      face_planeHom hn hgood _ _ R₁' _ _ _ _
    rw [g₂, g₀, g₁, IsIso.hom_inv_id] at hv
    obtain ⟨γ, hγ, e⟩ := hu
    obtain ⟨γ', hγ', e'⟩ := hv
    have eη : hW.degenerateCell 3 1 κ ≫ η = K' ≫ planeHom hn hgood hmid rfl h₁₃ :=
      (Category.assoc _ _ _).symm
    rw [eη, e, e']
    have hmid' : IsIso (u₁ ≫ v₁) := isIso_planeHom_zigzag hn hgood hzig (!o)
    rw [show (γ ≫ u₁) ≫ v₁ ≫ γ' = γ ≫ (u₁ ≫ v₁) ≫ γ' by simp only [Category.assoc]]
    infer_instance

include hgood hzig in
/-- **An algebra is, up to paths, a left and a right adjoint in the plane of duals.** -/
theorem hasAdjointCells_moritaPlane_of_composite :
    HasAdjointCells (moritaPlane S n) f := by
  have hs := Canon.Planar.Curve.isValid_straight (tag (some (0 : Fin 1)))
  have key : ∀ (o : Bool) (θ : ⦋1⦌ ⟶ ⦋4⦌) (t₀ : Fin 4), (t₀ : ℕ) % 2 = 0 →
      (fun t : Fin 4 => (some (bif o then t else t.rev) : Option (Fin 4)).bind
        (Canon.SegalGamma.ofSimplexHom θ).toFun) =
          (fun t => if t = t₀ then some (0 : Fin 1) else none) →
      SSet.π₀.mk (levelMap θ (strandSimplex hn hgood f o)) = SSet.π₀.mk f := by
    intro o θ t₀ ht h
    refine (π₀_edge_strandSimplex hn hgood o θ t₀ h hs (by rw [ht]; rfl)).trans ?_
    refine (Canon.Planar.π₀_mk_curveVertex_straight _ _ _ _ (fun _ => Subsingleton.elim
      (α := Fin 1) _ _) hgood (fun _ => len_planeIndex_le (Nat.zero_le _) _) f).trans ?_
    refine congrArg SSet.π₀.mk ?_
    have e₁ : tag (some (0 : Fin 1)) = 𝟙 (Canon.SegalGamma.mk 1) := tag_ext rfl
    have e₂ : planeConst n ⦋0⦌ = 𝟙 _ := by
      rw [planeConst, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _, CategoryTheory.Functor.map_id]
    show (((S.moritaGamma n).map (Prod.mkHom (tag (some (0 : Fin 1))) (planeConst n ⦋0⦌).op :
      (Canon.SegalGamma.mk 1, op (planeIndex n ⦋0⦌)) ⟶ _)).app _ f) = f
    rw [e₁, e₂]
    have h := (S.moritaGamma n).map_id (Canon.SegalGamma.mk 1, op (planeIndex n ⦋0⦌))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) f
  exact ⟨⟨_, isAdjunctionCell_strandSimplex hn hgood hzig false,
      key false _ 2 rfl (by decide)⟩,
    ⟨_, isAdjunctionCell_strandSimplex hn hgood hzig true, key true _ 2 rfl (by decide)⟩⟩

end HigherCat.Bridge
