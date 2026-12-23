/-
The value of a union of cobordisms on the two sides of a plane.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.FarUnion
import Canon.Lasagna.KhovanovTheory.Proofs.Split.TurnCharts
import Canon.Lemmas.Knot.Beside.MoveSide
import Canon.Lemmas.Knot.Beside.Translate
import Canon.Lemmas.Lasagna.GlTwo.Ball.TurnedCobordism
import Canon.Lemmas.Lasagna.GlTwo.Split.Union

/-!
# The value of a union

The values of two cobordisms on the two sides of a plane and that of their union commute with
the products.  The two parts are run one after the other.  A cobordism on the negative side
commutes with a still record that is slid far to the right, and a half turn brings a cobordism on
the positive side to the negative one.

## Main results

* `Lasagna.DrawnRecord.productCommutes_union`.
-/

noncomputable section

open CategoryTheory BarNatan Set
open scoped Manifold ContDiff TensorProduct

namespace Lasagna.DrawnRecord

open GlTwo (IsUnionOf SpaceLink RoundLink)

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k] {X X' Y Y' : DrawnRecord}
  {W W' : OrientedTangleDiagram []}

/-- Maps that commute with the products along exchanged unions commute with the products. -/
private theorem productCommutes_of_swap {A B Z A' B' Z' : OrientedTangleDiagram []}
    {w : A.Union B Z} {w' : A'.Union B' Z'} {f : ∀ r, khTotal so A r →ₗ[ℤ] khTotal so A' r}
    {g : ∀ r, khTotal so B r →ₗ[ℤ] khTotal so B' r} {e : ∀ r, khTotal so Z r →ₗ[ℤ] khTotal so Z' r}
    (hs : ProductCommutes so k w.swap w'.swap g f e) : ProductCommutes so k w w' f g e := by
  intro p q n hn x y
  have hn' : q + p = n := (add_comm q p).trans hn
  rw [khProduct_swap so k w p q n hn hn' x y, map_smul, hs q p n hn' y x,
    khProduct_swap so k w' p q n hn hn']

/-- A planar isotopy between frames of one record is valued at the identity. -/
private theorem value_planar {D : OrientedTangleDiagram []} {F F' : Knot.Frame D.toCode}
    (hF : D.IsPlaneRecord F) (hF' : D.IsPlaneRecord F') {R : Knot.LinkCobordism F.link F'.link}
    (hR : Knot.IsPlanarIsotopy F F' R) :
    value so ⟨D, F, hF⟩ ⟨D, F', hF'⟩ R = fun _ => LinearMap.id :=
  (isIntegralValue_value (X := ⟨D, F, hF⟩) (Y := ⟨D, F', hF'⟩) so R).eq
    (.of_isPlanarIsotopy_frames hF hF' hR)

/-- Cobordisms that make a square with planar isotopies have one value. -/
private theorem value_eq_of_square {D E : OrientedTangleDiagram []} {F F' : Knot.Frame D.toCode}
    {G G' : Knot.Frame E.toCode} (hF : D.IsPlaneRecord F) (hF' : D.IsPlaneRecord F')
    (hG : E.IsPlaneRecord G) (hG' : E.IsPlaneRecord G') {R : Knot.LinkCobordism F.link F'.link}
    (hR : Knot.IsPlanarIsotopy F F' R) {R' : Knot.LinkCobordism G.link G'.link}
    (hR' : Knot.IsPlanarIsotopy G G' R') {S : Knot.LinkCobordism F.link G.link}
    {S' : Knot.LinkCobordism F'.link G'.link} (h : (R.stack S').IsotopicB (S.stack R')) :
    value so ⟨D, F', hF'⟩ ⟨E, G', hG'⟩ S' = value so ⟨D, F, hF⟩ ⟨E, G, hG⟩ S := by
  funext r
  have e := congrFun (value_eq_of_isotopicB (X := ⟨D, F, hF⟩) (X' := ⟨E, G', hG'⟩) so h) r
  rw [value_stack so (X := ⟨D, F, hF⟩) (Y := ⟨D, F', hF'⟩) (Z := ⟨E, G', hG'⟩),
    value_stack so (X := ⟨D, F, hF⟩) (Y := ⟨E, G, hG⟩) (Z := ⟨E, G', hG'⟩),
    value_planar so hF hF' hR, value_planar so hG hG' hR'] at e
  exact (LinearMap.comp_id _).symm.trans (e.trans (LinearMap.id_comp _))

/-- Records with links on the two sides of a plane are side by side. -/
private theorem isLeftOf_of_sides {c : ℝ} (hX : ∀ x ∈ X.link.carrier, x 0 < c)
    (hY : ∀ x ∈ Y.link.carrier, c < x 0) : X.IsLeftOf Y :=
  ⟨c, fun i t => (X.diagram_apply_zero i t).trans_lt (hX _ (X.link.apply_mem_carrier i t)),
    fun j t => (hY _ (Y.link.apply_mem_carrier j t)).trans_eq (Y.diagram_apply_zero j t).symm⟩

/-- A cobordism on the negative side of a plane, beside a still record on the positive side. -/
private theorem productCommutes_union_left (u : X.diagram.Union Y.diagram W)
    (u' : X'.diagram.Union Y.diagram W') (h : X.IsLeftOf Y) (h' : X'.IsLeftOf Y) {c : ℝ}
    {S : Knot.LinkCobordism X.link X'.link}
    {T : Knot.LinkCobordism (X.beside Y u h).link (X'.beside Y u' h').link}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hY : ∀ x ∈ Y.link.carrier, c < x 0)
    (hT : IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y.link⟩)
      (U := ⟨_, (X.beside Y u h).link⟩) (U' := ⟨_, (X'.beside Y u' h').link⟩) T S
      (Knot.LinkCobordism.cylinder Y.link)) :
    ProductCommutes so k u u' (value so X X' S) (fun _ => LinearMap.id)
      (value so (X.beside Y u h) (X'.beside Y u' h') T) := by
  obtain ⟨b, hb⟩ := exists_productCommutes_far so k X X' S
  -- the still record slid far to the right
  set M : ℝ := max 0 (b - c)
  have hM : 0 ≤ M := le_max_left _ _
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 M
  set Y₁ : DrawnRecord := ⟨Y.diagram, Y.frame.move 0 v, Y.shows'.move 0 v⟩
  obtain ⟨J, hJ, -⟩ := Y.frame.exists_isPlanarIsotopy_translate v
  have hJc : ∀ p ∈ J.carrier, c < p.1 0 := fun p hp => by
    have h₁ := hY _ ((hJ p.1 p.2).1 hp)
    have h₂ : 0 ≤ Knot.LinkCobordism.trackProfile p.2 * M :=
      mul_nonneg (Real.smoothTransition.nonneg _) hM
    simp [v] at h₁
    linarith
  obtain ⟨hX, hX'⟩ : (∀ x ∈ X.link.carrier, x 0 < c) ∧ ∀ x ∈ X'.link.carrier, x 0 < c :=
    GlTwo.ends_subset (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩) (P := fun x => x 0 < c) hS
  have hY₁ : ∀ x ∈ Y₁.link.carrier, c < x 0 :=
    (GlTwo.ends_subset (L := ⟨_, Y.link⟩) (L' := ⟨_, Y₁.link⟩) (P := fun x => c < x 0) hJc).2
  have hfar : Y₁.IsFarRight b := fun j t => by
    have h₁ := hY _ (Y.link.apply_mem_carrier j t)
    rw [Y₁.diagram_apply_zero]
    show b < Knot.spaceMove 0 v (Y.link j t) 0
    rw [Knot.spaceMove_zero_eq]
    have h₂ : b - c ≤ M := le_max_right _ _
    simp [v]
    linarith
  have h₁ : X.IsLeftOf Y₁ := isLeftOf_of_sides hX hY₁
  have h₁' : X'.IsLeftOf Y₁ := isLeftOf_of_sides hX' hY₁
  have hav : S.AvoidsLink Y₁.link := fun p hp hx => lt_asymm (hS p hp) (hY₁ _ hx)
  -- a still record beside the sliding one is a planar isotopy
  have hplanar : ∀ {Z : DrawnRecord} {V : OrientedTangleDiagram []}
      (w : Z.diagram.Union Y.diagram V) (hZ : Z.IsLeftOf Y) (hZ₁ : Z.IsLeftOf Y₁),
      (∀ x ∈ Z.link.carrier, x 0 < c) →
      ∀ I : Knot.LinkCobordism (Z.beside Y w hZ).link (Z.beside Y₁ w hZ₁).link,
      IsUnionOf (L := ⟨_, Z.link⟩) (L' := ⟨_, Z.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y₁.link⟩)
        (U := ⟨_, (Z.beside Y w hZ).link⟩) (U' := ⟨_, (Z.beside Y₁ w hZ₁).link⟩) I
        (Knot.LinkCobordism.cylinder Z.link) J →
      Knot.IsPlanarIsotopy (Z.beside Y w hZ).frame (Z.beside Y₁ w hZ₁).frame I := by
    intro Z V w hZ hZ₁ hZc I hI
    refine Knot.Frame.isPlanarIsotopy_beside_moveRight w.toCodeUnion Z.frame Y.frame hZ.apart
      hZ₁.apart (a := fun _ => 0) (b := fun t => Knot.LinkCobordism.trackProfile t • v)
      contDiff_const (Knot.LinkCobordism.contDiff_trackProfile.smul contDiff_const) rfl
      (by simp [Knot.LinkCobordism.trackProfile_of_le]) rfl
      (by simp [Knot.LinkCobordism.trackProfile_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)])
      (fun t i j s r e => ?_) I fun t _ x => ?_
    · have e₀ : Z.frame.diagram i s 0 = Diagram.planeRot 0 (Y.frame.diagram j r) 0 +
          Diagram.vertProj (Knot.LinkCobordism.trackProfile t • v) 0 :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
      have h₁ := hZc _ (Z.link.apply_mem_carrier i s)
      have h₂ : c < Y.frame.diagram j r 0 :=
        (hY _ (Y.link.apply_mem_carrier j r)).trans_eq (Y.diagram_apply_zero j r).symm
      have h₃ : 0 ≤ Knot.LinkCobordism.trackProfile t * M :=
        mul_nonneg (Real.smoothTransition.nonneg _) hM
      rw [Z.diagram_apply_zero i s] at e₀
      simp [Diagram.planeRot, Diagram.vertProj, v] at e₀
      linarith
    · rw [hI.1]
      refine or_congr Iff.rfl ((hJ x t).trans ⟨fun hx => ⟨_, hx, ?_⟩, ?_⟩)
      · rw [Knot.spaceMove_zero_eq, sub_add_cancel]
      · rintro ⟨y, hy, rfl⟩
        rwa [Knot.spaceMove_zero_eq, add_sub_cancel_right]
  have hl : ∀ {Z : DrawnRecord}, (∀ x ∈ Z.link.carrier, x 0 < c) →
      ∀ p ∈ (Knot.LinkCobordism.cylinder Z.link).carrier, p.1 0 < c := fun hZ p hp => hZ _ hp
  obtain ⟨R, hR⟩ := GlTwo.exists_isUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩)
    (K := ⟨_, Y.link⟩) (K' := ⟨_, Y₁.link⟩) _ J (hl hX) hJc ⟨c, hX, hY⟩ ⟨c, hX, hY₁⟩
  obtain ⟨R', hR'⟩ := GlTwo.exists_isUnionOf (L := ⟨_, X'.link⟩) (L' := ⟨_, X'.link⟩)
    (K := ⟨_, Y.link⟩) (K' := ⟨_, Y₁.link⟩) _ J (hl hX') hJc ⟨c, hX', hY⟩ ⟨c, hX', hY₁⟩
  obtain ⟨T₁, hT₁⟩ := GlTwo.exists_isUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩)
    (K := ⟨_, Y₁.link⟩) (K' := ⟨_, Y₁.link⟩) S (Knot.LinkCobordism.cylinder Y₁.link) hS
    (fun p hp => hY₁ _ hp) ⟨c, hX, hY₁⟩ ⟨c, hX', hY₁⟩
  obtain ⟨U, hU⟩ := GlTwo.exists_isUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩)
    (K := ⟨_, Y.link⟩) (K' := ⟨_, Y₁.link⟩) S J hS hJc ⟨c, hX, hY⟩ ⟨c, hX', hY₁⟩
  have hTR := (GlTwo.isotopicB_union_interchange hS hJc hU).1 (h := ⟨c, hX', hY⟩)
    (T₁ := T) (T₂ := R') hT hR'
  have hRT := (GlTwo.isotopicB_union_interchange hS hJc hU).2 (h := ⟨c, hX, hY₁⟩)
    (T₁ := R) (T₂ := T₁) hR hT₁
  have hbeside : (S.beside Y₁.link hav).IsotopicB T₁ :=
    Knot.LinkCobordism.beside_isotopicB hav hT₁.1 hT₁.2.1 hT₁.2.2
  have hfinal : value so (X.beside Y₁ u h₁) (X'.beside Y₁ u' h₁') (S.beside Y₁.link hav) =
      value so (X.beside Y u h) (X'.beside Y u' h') T :=
    value_eq_of_square so (X.beside Y u h).shows' (X.beside Y₁ u h₁).shows'
      (X'.beside Y u' h').shows' (X'.beside Y₁ u' h₁').shows' (hplanar u h h₁ hX R hR)
      (hplanar u' h' h₁' hX' R' hR')
      (((Knot.LinkCobordism.IsotopicB.stack_right R hbeside).followedBy hRT.symm).followedBy hTR)
  intro p q n hn x y
  rw [← hfinal]
  exact hb Y₁ hfar u u' h₁ h₁' hav p q n hn x y

/-- A cobordism on the positive side of a plane, beside a still record on the negative side. -/
private theorem productCommutes_union_right (u : X.diagram.Union Y.diagram W)
    (u' : X.diagram.Union Y'.diagram W') (h : X.IsLeftOf Y) (h' : X.IsLeftOf Y') {c : ℝ}
    {S : Knot.LinkCobordism Y.link Y'.link}
    {T : Knot.LinkCobordism (X.beside Y u h).link (X.beside Y' u' h').link}
    (hX : ∀ x ∈ X.link.carrier, x 0 < c) (hS : ∀ p ∈ S.carrier, c < p.1 0)
    (hT : IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y'.link⟩)
      (U := ⟨_, (X.beside Y u h).link⟩) (U' := ⟨_, (X.beside Y' u' h').link⟩) T
      (Knot.LinkCobordism.cylinder X.link) S) :
    ProductCommutes so k u u' (fun _ => LinearMap.id) (value so Y Y' S)
      (value so (X.beside Y u h) (X.beside Y' u' h') T) := by
  have img : ∀ Z : DrawnRecord, RoundLink.IsImage GlTwo.halfTurnSphere
      (SpaceLink.round ⟨_, Z.link⟩) (SpaceLink.round ⟨_, (Z.turned Real.pi).link⟩) := fun Z =>
    GlTwo.isImage_halfTurn_of_forall (X := ⟨_, Z.link⟩) (Y := ⟨_, (Z.turned Real.pi).link⟩)
      (Equiv.refl _) (Z.turned_link_apply Real.pi)
  obtain ⟨S₁, R, R', cS, tR, tR', hSq⟩ := GlTwo.exists_halfTurned (L := ⟨_, Y.link⟩)
    (M := ⟨_, Y'.link⟩) S (img Y) (img Y')
  obtain ⟨T₁, P, P', cT, tP, tP', hTq⟩ := GlTwo.exists_halfTurned (L := ⟨_, (X.beside Y u h).link⟩)
    (M := ⟨_, (X.beside Y' u' h').link⟩)
    (L' := ⟨_, ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).link⟩)
    (M' := ⟨_, ((Y'.turned Real.pi).beside (X.turned Real.pi) u'.swap h'.turned).link⟩) T
    (GlTwo.isImage_halfTurn_of_forall (Knot.swapEquiv _ _) (beside_turned_link_apply u h))
    (GlTwo.isImage_halfTurn_of_forall (Knot.swapEquiv _ _) (beside_turned_link_apply u' h'))
  have hd : Disjoint (Knot.LinkCobordism.cylinder X.link).carrier S.carrier :=
    disjoint_left.2 fun p hp hp' => lt_asymm (hX _ hp) (hS p hp')
  have hUn := (cT.isUnionOf (GlTwo.isCarried_cylinder (img X)) cS hT hd).symm
  have hS₁ : ∀ p ∈ S₁.carrier, p.1 0 < -c := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := (Set.ext_iff.1 cS.carrier p).1 hp
    have := hS q hq
    simp [GlTwo.sweep, GlTwo.Motion.ofSpaceMotion, GlTwo.halfTurn_apply, GlTwo.turn]
    linarith
  have hX₁ : ∀ x ∈ (X.turned Real.pi).link.carrier, -c < x 0 := fun x hx => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    have := hX _ (X.link.apply_mem_carrier i s)
    refine lt_of_lt_of_eq ?_ (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0)
      (X.turned_link_apply Real.pi i s)).symm
    show -c < GlTwo.turn Real.pi (X.link i s) 0
    simp [GlTwo.turn]
    linarith
  have hleft := productCommutes_union_left so k (X := Y.turned Real.pi) (X' := Y'.turned Real.pi)
    (Y := X.turned Real.pi) u.swap u'.swap h.turned h'.turned (S := S₁) (T := T₁) hS₁ hX₁ hUn
  have strip : ∀ {na nb na' nb' : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) na}
      {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) nb}
      {A' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) na'}
      {B' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) nb'} {R : Knot.LinkCobordism A A'}
      {S₁ : Knot.LinkCobordism A' B'} {S : Knot.LinkCobordism A B} {R' : Knot.LinkCobordism B B'},
      (R.stack (S₁.stack (Knot.LinkCobordism.cylinder B'))).IsotopicB
        ((Knot.LinkCobordism.cylinder A).stack (S.stack R')) →
      (R.stack S₁).IsotopicB (S.stack R') := fun hq =>
    (Knot.LinkCobordism.IsotopicB.stack_right _
      (Knot.LinkCobordism.isotopic_stack_cylinder _)).followedBy
        (hq.followedBy (Knot.LinkCobordism.isotopic_cylinder_stack _).symm)
  have planar : ∀ {Z : DrawnRecord} {Q : Knot.LinkCobordism Z.link (Z.turned Real.pi).link},
      GlTwo.IsTurnTrack (L := ⟨_, Z.link⟩) (M := ⟨_, (Z.turned Real.pi).link⟩) Real.pi
        (fun t => Real.pi * GlTwo.ramp t) Q →
      Knot.IsPlanarIsotopy Z.frame (Z.turned Real.pi).frame Q := fun {Z Q} hQ =>
    GlTwo.Chart.isPlanarIsotopy_turned (L := ⟨_, Z.link⟩) (L' := ⟨_, (Z.turned Real.pi).link⟩)
      Z hQ Q hQ.2.2
  have planar' : ∀ {Z Z' : DrawnRecord} {V : OrientedTangleDiagram []}
      (w : Z.diagram.Union Z'.diagram V) (hw : Z.IsLeftOf Z')
      {Q : Knot.LinkCobordism (Z.beside Z' w hw).link
        ((Z'.turned Real.pi).beside (Z.turned Real.pi) w.swap hw.turned).link},
      GlTwo.IsTurnTrack (L := ⟨_, (Z.beside Z' w hw).link⟩)
        (M := ⟨_, ((Z'.turned Real.pi).beside (Z.turned Real.pi) w.swap hw.turned).link⟩)
        Real.pi (fun t => Real.pi * GlTwo.ramp t) Q →
      Knot.IsPlanarIsotopy (Z.beside Z' w hw).frame
        ((Z'.turned Real.pi).beside (Z.turned Real.pi) w.swap hw.turned).frame Q :=
    fun {Z Z' V} w hw {Q} hQ => isPlanarIsotopy_beside_turned w hw hQ.1 (by simp) (by simp) Q
      hQ.2.2
  have eS : value so (Y.turned Real.pi) (Y'.turned Real.pi) S₁ = value so Y Y' S :=
    value_eq_of_square so Y.shows' (Y.turned Real.pi).shows' Y'.shows'
      (Y'.turned Real.pi).shows' (planar tR) (planar tR') (strip hSq)
  have eT : value so ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned)
      ((Y'.turned Real.pi).beside (X.turned Real.pi) u'.swap h'.turned) T₁ =
        value so (X.beside Y u h) (X.beside Y' u' h') T :=
    value_eq_of_square so (X.beside Y u h).shows'
      ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).shows'
      (X.beside Y' u' h').shows'
      ((Y'.turned Real.pi).beside (X.turned Real.pi) u'.swap h'.turned).shows' (planar' u h tP)
      (planar' u' h' tP') (strip hTq)
  refine productCommutes_of_swap so k ?_
  rw [← eS, ← eT]
  exact hleft

/-- **The values of cobordisms on the two sides of a plane and of their union commute with the
products.** -/
theorem productCommutes_union
    {X X' Y Y' : DrawnRecord} {W W' : OrientedTangleDiagram []}
    (u : X.diagram.Union Y.diagram W) (u' : X'.diagram.Union Y'.diagram W') (h : X.IsLeftOf Y)
    (h' : X'.IsLeftOf Y') {c : ℝ} {S : Knot.LinkCobordism X.link X'.link}
    {S' : Knot.LinkCobordism Y.link Y'.link}
    {T : Knot.LinkCobordism (X.beside Y u h).link (X'.beside Y' u' h').link}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS' : ∀ p ∈ S'.carrier, c < p.1 0)
    (hT : GlTwo.IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩) (K := ⟨_, Y.link⟩)
      (K' := ⟨_, Y'.link⟩) (U := ⟨_, (X.beside Y u h).link⟩)
      (U' := ⟨_, (X'.beside Y' u' h').link⟩) T S S') :
    ProductCommutes so k u u' (value so X X' S) (value so Y Y' S')
      (value so (X.beside Y u h) (X'.beside Y' u' h') T) := by
  obtain ⟨-, hX'⟩ : (∀ x ∈ X.link.carrier, x 0 < c) ∧ ∀ x ∈ X'.link.carrier, x 0 < c :=
    GlTwo.ends_subset (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩) (P := fun x => x 0 < c) hS
  obtain ⟨hY, hY'⟩ : (∀ x ∈ Y.link.carrier, c < x 0) ∧ ∀ x ∈ Y'.link.carrier, c < x 0 :=
    GlTwo.ends_subset (L := ⟨_, Y.link⟩) (L' := ⟨_, Y'.link⟩) (P := fun x => c < x 0) hS'
  obtain ⟨V, ⟨v⟩⟩ := OrientedTangleDiagram.exists_union X'.diagram Y.diagram
  have hm : X'.IsLeftOf Y := isLeftOf_of_sides hX' hY
  obtain ⟨T₁, hT₁⟩ := GlTwo.exists_isUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩)
    (K := ⟨_, Y.link⟩) (K' := ⟨_, Y.link⟩) S (Knot.LinkCobordism.cylinder Y.link) hS
    (fun p hp => hY _ hp)
    (GlTwo.isSeparated_ends (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩) (K := ⟨_, Y.link⟩)
      (K' := ⟨_, Y'.link⟩) hS hS').1 ⟨c, hX', hY⟩
  obtain ⟨T₂, hT₂⟩ := GlTwo.exists_isUnionOf (L := ⟨_, X'.link⟩) (L' := ⟨_, X'.link⟩)
    (K := ⟨_, Y.link⟩) (K' := ⟨_, Y'.link⟩) (Knot.LinkCobordism.cylinder X'.link) S'
    (fun p hp => hX' _ hp) hS' ⟨c, hX', hY⟩ ⟨c, hX', hY'⟩
  have hiso := (GlTwo.isotopicB_union_interchange hS hS' hT).1 (h := ⟨c, hX', hY⟩)
    (T₁ := T₁) (T₂ := T₂) hT₁ hT₂
  have hcomp := (productCommutes_union_right so k v u' hm h' (T := T₂) hX' hS' hT₂).comp
    (productCommutes_union_left so k u v h hm (T := T₁) hS hY hT₁)
  intro p q n hn x y
  refine Eq.trans ?_ (hcomp p q n hn x y)
  exact congrArg (fun g : khTotal so W n →ₗ[ℤ] khTotal so W' n => g.baseChange k _)
    ((congrFun (value_eq_of_isotopicB so hiso) n).trans
      (value_stack so (X := X.beside Y u h) (Y := X'.beside Y v hm) (Z := X'.beside Y' u' h')
        T₁ T₂ n))

end Lasagna.DrawnRecord

end
