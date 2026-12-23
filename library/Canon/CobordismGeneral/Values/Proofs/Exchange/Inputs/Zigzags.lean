import Canon.CobordismGeneral.Values.Proofs.Exchange.WordsOfChain
import Canon.CobordismGeneral.Values.Proofs.Reversed.AdjointCells
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerSlab

/-!
# Zigzags of a word system from the triangle identities in the plane

The point over the chain of four alternating letters is a 4-simplex of the pinned plane whose
edges are the points of the words.  When the cells of a unit and a counit satisfy the triangle
identities on it, both zigzags of the word system are isomorphic to identities: composites and
whiskerings have as cells the pastings on this simplex, and a 1-morphism is known by its cell.

## Main definitions and results

* `CobordismGeneral.Exchange.WordPoints.zigzagSimplex`: the 4-simplex of four letters.
* `WordPoints.arrow_fibreClass_hcomp`: composites of pairs of words have horizontal composites as
  cells.
* `WordPoints.nonempty_zigzags`: **triangle identities give zigzags.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange.WordPoints

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  {mark : Bool → Objects W} (T : WordPoints W mark) (hW : IsTripleSegal W)

/-- A part of the point over a chain is the point of that part, in the pinned plane. -/
theorem levelMap_sectionPoint_point {k m : ℕ} {p : ComposableArrows WordEnd k}
    {q : ComposableArrows WordEnd m} (θ : ⦋m⦌ ⟶ ⦋k⦌) (e : (nerve WordEnd).map θ.op p = q)
    {c : ChainShape (Objects W)} (g : wordShape mark q ⟶ c) :
    levelMap (ChainShape.Hom.index g ≫ θ) (sectionPoint (wordShape mark p) (T.point p)) =
      sectionPoint c (T.image hW q g).mark := by
  subst e
  refine (levelMap_sectionPoint (wordRestrict mark p θ ≫ g) (T.point p)).trans
    (congrArg (sectionPoint c) ?_)
  exact congrArg MarkedBicat.mark
    (T.image_eq hW θ rfl (wordRestrict mark p θ ≫ g) g rfl)

/-- An edge of the point over a chain is the point of a word. -/
theorem edgeOf_sectionPoint_point {k : ℕ} {p : ComposableArrows WordEnd k} {i j : Fin (k + 1)}
    {a b : Bool} {n : ℕ} {hn : IsAlternating a b n}
    (e : (nerve WordEnd).map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op p = oneWord n hn) :
    edgeOf (Bridge.pinned (plane W)) (sectionPoint (wordShape mark p) (T.point p)) i j =
      sectionPoint (edgeShape (mark a) (mark b)) ((T.wordSystem hW).word n hn).mark :=
  (congrArg (fun θ => levelMap θ (sectionPoint (wordShape mark p) (T.point p)))
    (Category.id_comp _).symm).trans (T.levelMap_sectionPoint_point hW _ e (oneShape n hn))

/-- A triangle of the point over a chain is the point of a pair of words. -/
theorem triangleOf_sectionPoint_point {k : ℕ} {p : ComposableArrows WordEnd k}
    {i j l : Fin (k + 1)} {a b c : Bool} {m n r : ℕ} {hm : IsAlternating a b m}
    {hn : IsAlternating b c n} (hr : m + n = r)
    (e : (nerve WordEnd).map (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ l) le_sup_left
      le_sup_left).op p = twoWords hm hn) :
    triangleOf (Bridge.pinned (plane W)) (sectionPoint (wordShape mark p) (T.point p)) i j l =
      pairPoint hW ((T.wordSystem hW).pair hm hn hr) :=
  (congrArg (fun θ => levelMap θ (sectionPoint (wordShape mark p) (T.point p)))
    (Category.id_comp _).symm).trans (T.levelMap_sectionPoint_point hW _ e (twoShape hW hm hn))

variable {hW}

/-- The triangle on the three vertices of a triangle is the triangle. -/
theorem triangleOf_self (t : levelPoint (Bridge.pinned (plane W)) 2) :
    triangleOf (Bridge.pinned (plane W)) t 0 1 2 = t :=
  (congrArg (fun θ : ⦋2⦌ ⟶ ⦋2⦌ => levelMap θ t)
    (by decide : SimplexCategory.mkOfLeComp (0 : Fin 3) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left
      le_sup_left = 𝟙 _)).trans (by simp [levelMap])

variable (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p))

include hcomp in
/-- **Composites of pairs of words have horizontal composites as cells.** -/
theorem arrow_fibreClass_hcomp {o₀ o₁ o₂ : Objects W}
    {a a' : FibreBicat hW (edgeShape o₀ o₁)} {b b' : FibreBicat hW (edgeShape o₁ o₂)}
    {d d' : FibreBicat hW (edgeShape o₀ o₂)}
    (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW o₀ o₁ o₂) a b d)
    (w' : CompObj (isSegalFamily_chainFibre hW) (pairShape hW o₀ o₁ o₂) a' b' d')
    {N : ℕ} {Ω : levelPoint (Bridge.pinned (plane W)) N} {i j k i' j' k' : Fin (N + 1)}
    {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (hP : triangleOf _ Ω i j k = pairPoint hW w) (hQ : triangleOf _ Ω i' j' k' = pairPoint hW w')
    {α : (isMarked_plane hW).isPinned.Cell (edgeOf _ Ω i j) (edgeOf _ Ω i' j')}
    {β : (isMarked_plane hW).isPinned.Cell (edgeOf _ Ω j k) (edgeOf _ Ω j' k')} {p : a ⟶ a'}
    {q : b ⟶ b'}
    (hp : HoPoint.arrow (fibreClass (c := edgeShape o₀ o₁) hW p) = HoPoint.arrow α)
    (hq : HoPoint.arrow (fibreClass (c := edgeShape o₁ o₂) hW q) = HoPoint.arrow β) :
    HoPoint.arrow (fibreClass (c := edgeShape o₀ o₂) hW ((CompObj.comp w w').obj (p, q))) =
      HoPoint.arrow ((isMarked_plane hW).isPinned.hcomp hij hjk hij' hjk' α β) := by
  have hT := (triangleOf_self (pairPoint hW w)).trans hP.symm
  have hT' := hQ.trans (triangleOf_self (pairPoint hW w')).symm
  have side : ∀ {N M : ℕ} {ω : levelPoint (Bridge.pinned (plane W)) N}
      {ω' : levelPoint (Bridge.pinned (plane W)) M} {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)},
      i ≤ j → j ≤ k → i' ≤ j' → j' ≤ k' →
        triangleOf _ ω i j k = triangleOf _ ω' i' j' k' →
        edgeOf _ ω i j = edgeOf _ ω' i' j' ∧ edgeOf _ ω j k = edgeOf _ ω' j' k' ∧
          edgeOf _ ω i k = edgeOf _ ω' i' k' := by
    intro N M ω ω' i j k i' j' k' h h' g g' e
    exact ⟨(IsPinned.levelMap_δ_two ω i j k).symm.trans
        ((congrArg (levelMap _) e).trans (IsPinned.levelMap_δ_two ω' i' j' k')),
      (IsPinned.levelMap_δ_zero ω h h').symm.trans
        ((congrArg (levelMap _) e).trans (IsPinned.levelMap_δ_zero ω' g g')),
      (IsPinned.levelMap_δ_one ω h h').symm.trans
        ((congrArg (levelMap _) e).trans (IsPinned.levelMap_δ_one ω' g g'))⟩
  obtain ⟨e₂, e₀, e₁⟩ := side (by decide) (by decide) hij hjk hT
  obtain ⟨e₂', e₀', e₁'⟩ := side hij' hjk' (by decide) (by decide) hT'
  rw [arrow_fibreClass_compObj hW w w' hcomp p q
    (φ := eqToHom (congrArg HoPoint.mk e₂) ≫ α ≫ eqToHom (congrArg HoPoint.mk e₂'))
    (ψ := eqToHom (congrArg HoPoint.mk e₀) ≫ β ≫ eqToHom (congrArg HoPoint.mk e₀'))
    (hp.trans (HoPoint.arrow_congr _ _ _).symm) (hq.trans (HoPoint.arrow_congr _ _ _).symm),
    ← paste_comp (ω' := Ω) (hij' := hij) (hjk' := hjk),
    ← paste_comp (ω' := Ω) (hij' := hij') (hjk' := hjk'),
    paste_eqToHom (isMarked_plane hW).isPinned hT e₂ e₀ e₁,
    paste_eqToHom (isMarked_plane hW).isPinned hT' e₂' e₀' e₁', paste_self]
  exact HoPoint.arrow_congr _ _ _

include hcomp in
/-- An identification of points is the cell of an identity. -/
theorem arrow_fibreClass_id {c : ChainShape (Objects W)} {a : FibreBicat hW c}
    {s t : HoPoint ((isMarked_plane hW).isPinned.segal c.len)} (e : s = t)
    (hs : s.point = sectionPoint c a.mark) :
    HoPoint.arrow (fibreClass hW (𝟙 a)) = HoPoint.arrow (eqToHom e) := by
  rw [fibreClass_id hW hcomp, HoPoint.arrow_id, HoPoint.arrow_eqToHom, hs]

include hcomp in
/-- Whiskering on the right has as cell the composite with the identity of the shared side. -/
theorem arrow_fibreClass_whiskRight {o₀ o₁ o₂ : Objects W}
    {a a' : FibreBicat hW (edgeShape o₀ o₁)} {b : FibreBicat hW (edgeShape o₁ o₂)}
    {d d' : FibreBicat hW (edgeShape o₀ o₂)}
    (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW o₀ o₁ o₂) a b d)
    (w' : CompObj (isSegalFamily_chainFibre hW) (pairShape hW o₀ o₁ o₂) a' b d')
    {N : ℕ} {Ω : levelPoint (Bridge.pinned (plane W)) N} {i j k i' : Fin (N + 1)}
    {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j}
    (hP : triangleOf _ Ω i j k = pairPoint hW w) (hQ : triangleOf _ Ω i' j k = pairPoint hW w')
    (hb : edgeOf _ Ω j k = sectionPoint (edgeShape o₁ o₂) b.mark)
    {α : (isMarked_plane hW).isPinned.Cell (edgeOf _ Ω i j) (edgeOf _ Ω i' j)} {p : a ⟶ a'}
    (hp : HoPoint.arrow (fibreClass (c := edgeShape o₀ o₁) hW p) = HoPoint.arrow α) :
    HoPoint.arrow (fibreClass (c := edgeShape o₀ o₂) hW ((CompObj.whiskRight w w').obj p)) =
      HoPoint.arrow ((isMarked_plane hW).isPinned.hcomp hij hjk hij' hjk α (𝟙 _)) :=
  arrow_fibreClass_hcomp hcomp w w' hP hQ (q := 𝟙 b) hp
    (arrow_fibreClass_id (c := edgeShape o₁ o₂) hcomp (s := ⟨_⟩) rfl hb)

include hcomp in
/-- Whiskering on the left has as cell the composite with the identity of the shared side. -/
theorem arrow_fibreClass_whiskLeft {o₀ o₁ o₂ : Objects W}
    {a : FibreBicat hW (edgeShape o₀ o₁)} {b b' : FibreBicat hW (edgeShape o₁ o₂)}
    {d d' : FibreBicat hW (edgeShape o₀ o₂)}
    (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW o₀ o₁ o₂) a b d)
    (w' : CompObj (isSegalFamily_chainFibre hW) (pairShape hW o₀ o₁ o₂) a b' d')
    {N : ℕ} {Ω : levelPoint (Bridge.pinned (plane W)) N} {i j k k' : Fin (N + 1)}
    {hij : i ≤ j} {hjk : j ≤ k} {hjk' : j ≤ k'}
    (hP : triangleOf _ Ω i j k = pairPoint hW w) (hQ : triangleOf _ Ω i j k' = pairPoint hW w')
    (ha : edgeOf _ Ω i j = sectionPoint (edgeShape o₀ o₁) a.mark)
    {β : (isMarked_plane hW).isPinned.Cell (edgeOf _ Ω j k) (edgeOf _ Ω j k')} {q : b ⟶ b'}
    (hq : HoPoint.arrow (fibreClass (c := edgeShape o₁ o₂) hW q) = HoPoint.arrow β) :
    HoPoint.arrow (fibreClass (c := edgeShape o₀ o₂) hW ((CompObj.whiskLeft w w').obj q)) =
      HoPoint.arrow ((isMarked_plane hW).isPinned.hcomp hij hjk hij hjk' (𝟙 _) β) :=
  arrow_fibreClass_hcomp hcomp w w' hP hQ (p := 𝟙 a)
    (arrow_fibreClass_id (c := edgeShape o₀ o₁) hcomp (s := ⟨_⟩) rfl ha) hq

variable {x y : Bool} (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)

/-- The chain of four letters, the second letter first. -/
abbrev zigzagChain : ComposableArrows WordEnd 4 :=
  ComposableArrows.mk₄ (wordArrow 1 hh) (wordArrow 1 hf) (wordArrow 1 hh) (wordArrow 1 hf)

/-- The 4-simplex of the pinned plane over four letters. -/
def zigzagSimplex : levelPoint (Bridge.pinned (plane W)) 4 :=
  sectionPoint (wordShape mark (zigzagChain hf hh)) (T.point (zigzagChain hf hh))

/-- Its second and last sides are the first letter. -/
theorem zigzagSimplex_first (hW : IsTripleSegal W) :
    edgeOf _ (T.zigzagSimplex hf hh) 1 2 = edgeOf _ (T.zigzagSimplex hf hh) 3 4 :=
  (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hf) (eq_oneWord rfl rfl rfl)).trans
    (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hf) (eq_oneWord rfl rfl rfl)).symm

/-- Its first and third sides are the second letter. -/
theorem zigzagSimplex_second (hW : IsTripleSegal W) :
    edgeOf _ (T.zigzagSimplex hf hh) 0 1 = edgeOf _ (T.zigzagSimplex hf hh) 2 3 :=
  (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hh) (eq_oneWord rfl rfl rfl)).trans
    (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hh) (eq_oneWord rfl rfl rfl)).symm

/-- The identification of the two copies of the first letter. -/
abbrev firstSide (hW : IsTripleSegal W) :
    (isMarked_plane hW).isPinned.Cell (edgeOf _ (T.zigzagSimplex hf hh) 1 2)
    (edgeOf _ (T.zigzagSimplex hf hh) 3 4) :=
  eqToHom (congrArg HoPoint.mk (T.zigzagSimplex_first hf hh hW))

/-- The identification of the two copies of the second letter. -/
abbrev secondSide (hW : IsTripleSegal W) :
    (isMarked_plane hW).isPinned.Cell (edgeOf _ (T.zigzagSimplex hf hh) 0 1)
    (edgeOf _ (T.zigzagSimplex hf hh) 2 3) :=
  eqToHom (congrArg HoPoint.mk (T.zigzagSimplex_second hf hh hW))

variable {u : (T.wordSystem hW).empty x ⟶ (T.wordSystem hW).loop hf hh}
  {v : (T.wordSystem hW).loop hh hf ⟶ (T.wordSystem hW).empty y}
  {η : (isMarked_plane hW).isPinned.Cell (edgeOf _ (T.zigzagSimplex hf hh) 1 1)
    (edgeOf _ (T.zigzagSimplex hf hh) 1 3)}
  {ε : (isMarked_plane hW).isPinned.Cell (edgeOf _ (T.zigzagSimplex hf hh) 0 2)
    (edgeOf _ (T.zigzagSimplex hf hh) 2 2)}

include hcomp in
/-- The cell of the zigzag at the first letter. -/
theorem arrow_fibreClass_leftZigzag (hu : HoPoint.arrow (fibreClass hW u) = HoPoint.arrow η)
    (hv : HoPoint.arrow (fibreClass hW v) = HoPoint.arrow ε) :
    HoPoint.arrow (fibreClass (c := edgeShape (mark x) (mark y)) hW
        ((T.wordSystem hW).unitThenLetter hf hh u ≫
          (T.wordSystem hW).letterThenCounit hf hh v)) =
      HoPoint.arrow ((isMarked_plane hW).isPinned.leftZigzag (T.firstSide hf hh hW)
        (T.secondSide hf hh hW) η ε) := by
  have e₁ : edgeOf _ (T.zigzagSimplex hf hh) 3 3 = edgeOf _ (T.zigzagSimplex hf hh) 1 1 :=
    (T.edgeOf_sectionPoint_point hW (n := 0) (hn := IsAlternating.zero x)
      (eq_oneWord rfl rfl rfl)).trans (T.edgeOf_sectionPoint_point hW (n := 0)
      (hn := IsAlternating.zero x) (eq_oneWord rfl rfl rfl)).symm
  have e₂ : edgeOf _ (T.zigzagSimplex hf hh) 2 4 = edgeOf _ (T.zigzagSimplex hf hh) 0 2 :=
    (T.edgeOf_sectionPoint_point hW (n := 2) (hn := hh.add hf rfl)
      (eq_oneWord rfl rfl rfl)).trans (T.edgeOf_sectionPoint_point hW (n := 2)
      (hn := hh.add hf rfl) (eq_oneWord rfl rfl rfl)).symm
  have hs : (isMarked_plane hW).isPinned.sourceCell (ω := T.zigzagSimplex hf hh) (i := 3) (j := 4)
      (i' := 1) (j' := 2) (by decide) (by decide) (inv (T.firstSide hf hh hW)) =
        eqToHom (congrArg HoPoint.mk e₁) := by
    apply HoPoint.arrow_injective
    rw [IsPinned.sourceCell, IsPinned.arrow_degenerateCell, IsPinned.arrow_face, inv_eqToHom,
      HoPoint.arrow_eqToHom, HoArrow.map_id_arrow, HoArrow.map_id_arrow]
    refine Eq.trans ?_ (HoPoint.arrow_eqToHom _).symm
    exact congrArg HoArrow.id ((congrArg _ (IsPinned.levelMap_edge_vertex _
      (by decide : (3 : Fin 5) ≤ 4)).1).trans (levelMap_σ_vertex _ _))
  have hb : (isMarked_plane hW).isPinned.copyCounit (T.firstSide hf hh hW)
      (T.secondSide hf hh hW) ε =
      eqToHom (congrArg HoPoint.mk e₂) ≫ ε := by
    rw [IsPinned.copyCounit, ← paste_self, inv_eqToHom, inv_eqToHom]
    refine congrArg (· ≫ ε) (paste_eqToHom (isMarked_plane hW).isPinned ?_
      (T.zigzagSimplex_second hf hh hW).symm (T.zigzagSimplex_first hf hh hW).symm e₂)
    exact (T.triangleOf_sectionPoint_point hW (hm := hh) (hn := hf) rfl
      (eq_twoWords rfl rfl rfl rfl rfl)).trans (T.triangleOf_sectionPoint_point hW (hm := hh)
      (hn := hf) rfl (eq_twoWords rfl rfl rfl rfl rfl)).symm
  have hu' : HoPoint.arrow (fibreClass hW u) =
      HoPoint.arrow (eqToHom (congrArg HoPoint.mk e₁) ≫ η) := by
    rw [hu, ← HoPoint.arrow_congr (congrArg HoPoint.mk e₁) η rfl, eqToHom_refl,
      Category.comp_id]
  have hv' : HoPoint.arrow (fibreClass hW v) =
      HoPoint.arrow (eqToHom (congrArg HoPoint.mk e₂) ≫ ε) := by
    rw [hv, ← HoPoint.arrow_congr (congrArg HoPoint.mk e₂) ε rfl, eqToHom_refl,
      Category.comp_id]
  rw [IsPinned.leftZigzag, hs, hb]
  rw [fibreClass_comp hW hcomp]
  exact arrow_comp_congr
    (arrow_fibreClass_whiskRight hcomp ((T.wordSystem hW).pair (IsAlternating.zero x) hf rfl)
      ((T.wordSystem hW).pair (hf.add hh rfl) hf (rfl : 2 + 1 = 3))
      (T.triangleOf_sectionPoint_point hW (hm := (IsAlternating.zero x)) (hn := hf) (r := 1) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.triangleOf_sectionPoint_point hW (hm := (hf.add hh rfl)) (hn := hf) (r := 3) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hf) (eq_oneWord rfl rfl rfl)) hu')
    (arrow_fibreClass_whiskLeft hcomp ((T.wordSystem hW).pair hf (hh.add hf rfl) (rfl : 1 + 2 = 3))
      ((T.wordSystem hW).pair hf (IsAlternating.zero y) rfl)
      (T.triangleOf_sectionPoint_point hW (hm := hf) (hn := (hh.add hf rfl)) (r := 3) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.triangleOf_sectionPoint_point hW (hm := hf) (hn := (IsAlternating.zero y)) (r := 1) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hf) (eq_oneWord rfl rfl rfl)) hv')

include hcomp in
/-- The cell of the zigzag at the second letter. -/
theorem arrow_fibreClass_rightZigzag (hu : HoPoint.arrow (fibreClass hW u) = HoPoint.arrow η)
    (hv : HoPoint.arrow (fibreClass hW v) = HoPoint.arrow ε) :
    HoPoint.arrow (fibreClass (c := edgeShape (mark y) (mark x)) hW
        ((T.wordSystem hW).letterThenUnit hf hh u ≫
          (T.wordSystem hW).counitThenLetter hf hh v)) =
      HoPoint.arrow ((isMarked_plane hW).isPinned.rightZigzag η ε) := by
  rw [IsPinned.rightZigzag]
  rw [fibreClass_comp hW hcomp]
  exact arrow_comp_congr
    (arrow_fibreClass_whiskLeft hcomp ((T.wordSystem hW).pair hh (IsAlternating.zero x) rfl)
      ((T.wordSystem hW).pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))
      (T.triangleOf_sectionPoint_point hW (hm := hh) (hn := (IsAlternating.zero x)) (r := 1) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.triangleOf_sectionPoint_point hW (hm := hh) (hn := (hf.add hh rfl)) (r := 3) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hh) (eq_oneWord rfl rfl rfl)) hu)
    (arrow_fibreClass_whiskRight hcomp ((T.wordSystem hW).pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))
      ((T.wordSystem hW).pair (IsAlternating.zero y) hh rfl)
      (T.triangleOf_sectionPoint_point hW (hm := (hh.add hf rfl)) (hn := hh) (r := 3) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.triangleOf_sectionPoint_point hW (hm := (IsAlternating.zero y)) (hn := hh) (r := 1) rfl
        (eq_twoWords rfl rfl rfl rfl rfl))
      (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hh) (eq_oneWord rfl rfl rfl)) hv)

include hcomp in
/-- **Triangle identities give zigzags.** A unit and a counit whose cells satisfy the triangle
identities on the simplex of four letters have both zigzags isomorphic to identities. -/
theorem nonempty_zigzags (hu : HoPoint.arrow (fibreClass hW u) = HoPoint.arrow η)
    (hv : HoPoint.arrow (fibreClass hW v) = HoPoint.arrow ε)
    (hd : (isMarked_plane hW).isPinned.IsTriangleData (T.firstSide hf hh hW)
      (T.secondSide hf hh hW) η ε) :
    Nonempty ((T.wordSystem hW).Zigzags hf hh u v) := by
  have hl : (isMarked_plane hW).isPinned.leftZigzag (T.firstSide hf hh hW)
      (T.secondSide hf hh hW) η ε =
      eqToHom (congrArg HoPoint.mk (T.zigzagSimplex_first hf hh hW).symm) := by
    rw [← cancel_epi (T.firstSide hf hh hW), hd.left, eqToHom_trans, eqToHom_refl]
  have h₁ := T.arrow_fibreClass_leftZigzag hcomp hf hh hu hv
  have h₂ := T.arrow_fibreClass_rightZigzag hcomp hf hh hu hv
  rw [hl] at h₁
  rw [hd.right] at h₂
  have k₁ := arrow_fibreClass_id (hW := hW) hcomp (c := edgeShape (mark x) (mark y))
    (a := (T.wordSystem hW).word 1 hf)
    (congrArg HoPoint.mk (T.zigzagSimplex_first hf hh hW).symm)
    (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hf) (eq_oneWord rfl rfl rfl))
  have k₂ := arrow_fibreClass_id (hW := hW) hcomp (c := edgeShape (mark y) (mark x))
    (a := (T.wordSystem hW).word 1 hh)
    (congrArg HoPoint.mk (T.zigzagSimplex_second hf hh hW))
    (T.edgeOf_sectionPoint_point hW (n := 1) (hn := hh) (eq_oneWord rfl rfl rfl))
  exact ⟨⟨
    ((fibreClass_eq_iff hW hcomp).1 (HoPoint.arrow_injective (h₁.trans k₁.symm))).some,
    ((fibreClass_eq_iff hW hcomp).1 (HoPoint.arrow_injective (h₂.trans k₂.symm))).some⟩⟩

/-- The unit of an adjunction of the plane, read on the simplex, satisfies the triangle identities
with some counit. -/
theorem exists_isTriangleData {a b : PlaneBicat hW} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g)
    (A₁ : (⟨edgeOf _ (T.zigzagSimplex hf hh) 1 2⟩ :
      HoPoint ((isMarked_plane hW).isPinned.segal 1)) ≅ MarkedArr.point f)
    (B₂ : (⟨edgeOf _ (T.zigzagSimplex hf hh) 2 3⟩ :
      HoPoint ((isMarked_plane hW).isPinned.segal 1)) ≅ MarkedArr.point g) :
    ∃ ε, (isMarked_plane hW).isPinned.IsTriangleData (T.firstSide hf hh hW)
      (T.secondSide hf hh hW) (unitOn A₁ B₂ adj.unit) ε := by
  have hd := (isTriangleData_on_iff (asIso (T.secondSide hf hh hW) ≪≫ B₂) A₁ B₂
    ((asIso (T.firstSide hf hh hW)).symm ≪≫ A₁) adj.unit adj.counit).2
    ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩)
  refine ⟨counitOn (asIso (T.secondSide hf hh hW) ≪≫ B₂) A₁ adj.counit, ?_⟩
  have congr : ∀ (α' : (isMarked_plane hW).isPinned.Cell (edgeOf _ (T.zigzagSimplex hf hh) 1 2)
        (edgeOf _ (T.zigzagSimplex hf hh) 3 4))
      (β' : (isMarked_plane hW).isPinned.Cell (edgeOf _ (T.zigzagSimplex hf hh) 0 1)
        (edgeOf _ (T.zigzagSimplex hf hh) 2 3)) [IsIso α'] [IsIso β'] η' ε',
      (isMarked_plane hW).isPinned.IsTriangleData α' β' η' ε' →
      α' = T.firstSide hf hh hW → β' = T.secondSide hf hh hW →
      (isMarked_plane hW).isPinned.IsTriangleData (T.firstSide hf hh hW)
        (T.secondSide hf hh hW) η' ε' := by
    intro α' β' _ _ η' ε' h e₁ e₂
    subst e₁ e₂
    exact h
  exact congr _ _ _ _ hd (by simp) (by simp)

end CobordismGeneral.Exchange.WordPoints
