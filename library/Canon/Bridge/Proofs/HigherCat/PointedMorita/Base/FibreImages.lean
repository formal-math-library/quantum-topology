import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.FibreSetup

/-!
# Images of cells over a degenerate simplex

A cell between edges of a simplex which a map sends to the degenerate simplex on a point becomes
an endomorphism of the degenerate edge on that point; composition and horizontal composition both
become composition.  In a fibre over a point with a diagonal every automorphism of the degenerate
edge is the image of an automorphism of any edge at a vertex lying over the diagonal.

## Main definitions and results

* `HigherCat.Bridge.IsPinned.imageEnd`, with `imageEnd_comp`, `imageEnd_hcomp`
* `HigherCat.Bridge.IsPinned.edgeCell_self`, `edgeCell_eq_hcomp`
* `HigherCat.Bridge.IsBasedFibre.exists_automorphism`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

namespace IsPinned

variable (hW : IsPinned W) (hW' : IsPinned W') (φ : W ⟶ W') {N : ℕ} {ω : levelPoint W N}
  {x : levelPoint W' 0}

/-- The name of the image of an edge of a simplex over a degenerate simplex. -/
theorem mapPoint_edgeOf_point (hω : mapPoint φ ω = pointSimplex N x) (i j : Fin (N + 1)) :
    mapPoint φ (edgeOf W ω i j) = pointSimplex 1 x :=
  (mapPoint_edgeOf φ ω i j).trans
    ((congrArg (fun w => edgeOf W' w i j) hω).trans (edgeOf_pointSimplex x i j))

/-- The image of a cell between edges of a simplex over a degenerate simplex, as an endomorphism
of the degenerate edge. -/
noncomputable def imageEnd (hω : mapPoint φ ω = pointSimplex N x) {i j i' j' : Fin (N + 1)}
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) : hW'.PointEnd x :=
  hW.mapCell hW' φ (mapPoint_edgeOf_point φ hω i j) (mapPoint_edgeOf_point φ hω i' j') f

variable {hω : mapPoint φ ω = pointSimplex N x} {i j k i' j' k' i'' j'' : Fin (N + 1)}

/-- The arrow of the image is the image of the arrow. -/
theorem arrow_imageEnd (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    HoPoint.arrow (hW.imageEnd hW' φ hω f) = (HoPoint.arrow f).map (φ.app (op ⦋1⦌)) :=
  hW.arrow_mapCell hW' φ f

/-- Images of composites are composites of images. -/
theorem imageEnd_comp (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (g : hW.Cell (edgeOf W ω i' j') (edgeOf W ω i'' j'')) :
    hW.imageEnd hW' φ hω (f ≫ g) = hW.imageEnd hW' φ hω f ≫ hW.imageEnd hW' φ hω g :=
  hW.mapCell_comp hW' φ f g

/-- Images of identities are identities. -/
theorem imageEnd_id :
    hW.imageEnd hW' φ hω (𝟙 (⟨edgeOf W ω i j⟩ : HoPoint (hW.segal 1))) = 𝟙 _ :=
  hW.mapCell_id hW' φ

/-- Images of horizontal composites are composites of images. -/
theorem imageEnd_hcomp {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j'))
    (β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')) :
    hW.imageEnd hW' φ hω (hW.hcomp hij hjk hij' hjk' α β) =
      hW.imageEnd hW' φ hω α ≫ hW.imageEnd hW' φ hω β := by
  have key : ∀ (w : levelPoint W' N) (hw : w = pointSimplex N x)
      (α' : hW'.Cell (edgeOf W' w i j) (edgeOf W' w i' j'))
      (β' : hW'.Cell (edgeOf W' w j k) (edgeOf W' w j' k')) (a b c : hW'.PointEnd x),
      HoPoint.arrow a = HoPoint.arrow α' → HoPoint.arrow b = HoPoint.arrow β' →
      HoPoint.arrow c = HoPoint.arrow (hW'.hcomp hij hjk hij' hjk' α' β') → c = a ≫ b := by
    intro w hw α' β' a b c ha hb hc
    subst hw
    rw [HoPoint.arrow_injective (ha.trans (hW'.arrow_toPointEnd α').symm),
      HoPoint.arrow_injective (hb.trans (hW'.arrow_toPointEnd β').symm),
      HoPoint.arrow_injective (hc.trans (hW'.arrow_toPointEnd _).symm), hW'.toPointEnd_hcomp]
  refine key (mapPoint φ ω) hω (hW.mapEdge hW' φ α) (hW.mapEdge hW' φ β) _ _ _
    (by rw [arrow_imageEnd, arrow_mapEdge]) (by rw [arrow_imageEnd, arrow_mapEdge]) ?_
  rw [arrow_imageEnd, ← hW.mapCell_hcomp hW' φ, arrow_mapEdge]

/-- A cell from a simplex to itself is the identity on degenerate edges. -/
theorem edgeCell_self (Θ : hW.Cell ω ω) (i : Fin (N + 1)) : hW.edgeCell Θ i i = 𝟙 _ := by
  have h := hW.degenerateCell_natural Θ i i (𝟙 _) (𝟙 _)
  have h' : levelMap (SimplexCategory.σ (0 : Fin 1))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω) = edgeOf W ω i i := by
    refine levelMap_levelMap ?_ ω
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]
  have e : hW.edgeCell Θ i i = hW.face (SimplexCategory.σ (0 : Fin 1)) h' h'
      (hW.face (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) rfl rfl Θ) := by
    apply HoPoint.arrow_injective
    rw [edgeCell, arrow_face, arrow_face, arrow_face, HoArrow.map_map, ← Functor.map_comp,
      ← op_comp]
    congr 3
    ext q
    fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.σ]
  rw [e, hW.cell_zero_eq (hW.face _ rfl rfl Θ) (𝟙 _), face_id]

/-- The long edge of a cell between simplices is the horizontal composite of its short edges. -/
theorem edgeCell_eq_hcomp (Θ : hW.Cell ω ω) (hij : i ≤ j) (hjk : j ≤ k) :
    hW.edgeCell Θ i k = hW.hcomp hij hjk hij hjk (hW.edgeCell Θ i j) (hW.edgeCell Θ j k) := by
  rw [hW.hcomp_eq_face (hW.triangleFace Θ i j k)
    (hW.face_triangleFace Θ _ _ _ _ _ _ (by ext q; fin_cases q <;> rfl) _ _)
    (hW.face_triangleFace Θ _ _ _ _ _ _ (by
      ext q
      fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
        sup_of_le_right hij, sup_of_le_right hjk]) _ _)]
  exact (hW.face_triangleFace Θ _ _ _ _ _ _ (by
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hij, sup_of_le_right hjk, sup_of_le_right (hij.trans hjk)]) _ _).symm

end IsPinned

namespace IsBasedFibre

variable {SP SQ SA : Type u} {P Q A : SimplicialObject (SimplicialObject SSet.{u})}
  {j : P ⟶ Q} {p : Q ⟶ A} {Δ : A ⟶ Q} {x : levelPoint A 0} {o : levelPoint P 0}
  {σP : P _⦋0⦌ ⟶ discreteSpace SP} {σQ : Q _⦋0⦌ ⟶ discreteSpace SQ}
  {σA : A _⦋0⦌ ⟶ discreteSpace SA} (h : IsBasedFibre j p Δ x o σP σQ σA)

include h

/-- Images of cells of the fibre are identities of the base. -/
theorem imageEnd_mapEdge {N : ℕ} {z : levelPoint P N} {i k i' k' : Fin (N + 1)}
    (g : h.markedP.isPinned.Cell (edgeOf P z i k) (edgeOf P z i' k')) :
    h.markedQ.isPinned.imageEnd h.markedA.isPinned p (h.mapPoint_base z)
      (h.markedP.isPinned.mapEdge h.markedQ.isPinned j g) = 𝟙 _ := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_imageEnd, IsPinned.arrow_mapEdge, HoArrow.map_map,
    (h.fibre (op ⦋1⦌)).w, ← HoArrow.map_map,
    subsingleton_terminalSpace_arrow.elim ((HoPoint.arrow g).map (toTerminalSpace _))
      (HoArrow.id (((toTerminalSpace (P.obj (op ⦋1⦌))).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgeOf P z i k))),
    HoArrow.map_id_arrow, HoPoint.arrow_id]
  exact congrArg HoArrow.id (basePoint_app_zero x 1 _)

/-- An invertible endomorphism of the degenerate edge is the image of an automorphism of an edge
with one end over the diagonal. -/
theorem exists_automorphism {N : ℕ} {z : levelPoint Q N} (hz : mapPoint p z = pointSimplex N x)
    {i k : Fin (N + 1)} (hik : i ≤ k)
    (hv : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) z) =
        SSet.π₀.mk (mapPoint Δ x) ∨
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ k) z) = SSet.π₀.mk (mapPoint Δ x))
    (e : h.markedA.isPinned.PointEnd x) [IsIso e] :
    ∃ K : h.markedQ.isPinned.Cell (edgeOf Q z i k) (edgeOf Q z i k), IsIso K ∧
      h.markedQ.isPinned.imageEnd h.markedA.isPinned p hz K = e := by
  have hA := h.markedA.isPinned
  have hQ := h.markedQ.isPinned
  have loop : ∀ q : Fin (N + 1),
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ q) z) = SSet.π₀.mk (mapPoint Δ x) →
      ∃ K : hQ.Cell (edgeOf Q z q q) (edgeOf Q z q q), IsIso K ∧
        hQ.imageEnd hA p hz K = e := by
    intro q hq
    have hd : SSet.π₀.mk (edgeOf Q z q q) = SSet.π₀.mk (mapPoint Δ (pointSimplex 1 x)) := by
      rw [edgeOf_self, ← levelMap_mapPoint]
      exact IsMarked.π₀_levelMap_eq _ hq
    obtain ⟨ι⟩ : Nonempty ((⟨edgeOf Q z q q⟩ : HoPoint (hQ.segal 1)) ≅
        ⟨mapPoint Δ (pointSimplex 1 x)⟩) :=
      HoPoint.nonempty_iso_of_π₀_eq (p := ⟨_⟩) (q := ⟨_⟩) hd
    let ι₁ : hQ.Cell (edgeOf Q z q q) (mapPoint Δ (pointSimplex 1 x)) := ι.hom
    let ι₂ : hQ.Cell (mapPoint Δ (pointSimplex 1 x)) (edgeOf Q z q q) := ι.inv
    have hι : ι₁ ≫ ι₂ = 𝟙 _ := ι.hom_inv_id
    have : IsIso ι₁ := ι.isIso_hom
    have : IsIso ι₂ := ι.isIso_inv
    let K' : hQ.Cell (mapPoint Δ (pointSimplex 1 x)) (mapPoint Δ (pointSimplex 1 x)) :=
      hA.mapCell hQ Δ rfl rfl e
    have hK' : IsIso K' := hA.isIso_mapCell hQ Δ e
    refine ⟨ι₁ ≫ K' ≫ ι₂, @IsIso.comp_isIso _ _ _ _ _ ι₁ (K' ≫ ι₂) ‹_›
      (@IsIso.comp_isIso _ _ _ _ _ K' ι₂ hK' ‹_›), ?_⟩
    let u := hQ.mapCell hA p (IsPinned.mapPoint_edgeOf_point p hz q q)
      (h.mapPoint_diag (pointSimplex 1 x)) ι₁
    let v := hQ.mapCell hA p (h.mapPoint_diag (pointSimplex 1 x))
      (IsPinned.mapPoint_edgeOf_point p hz q q) ι₂
    have huv : u ≫ v = 𝟙 _ := by
      refine (hQ.mapCell_comp hA p ι₁ ι₂).symm.trans ?_
      rw [hι, hQ.mapCell_id hA p]
    have hK : hQ.mapCell hA p (h.mapPoint_diag (pointSimplex 1 x))
        (h.mapPoint_diag (pointSimplex 1 x)) K' = e := by
      apply HoPoint.arrow_injective
      rw [IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, HoArrow.map_map]
      refine (congrArg (fun f : A ⟶ A => (HoPoint.arrow e).map (f.app (op ⦋1⦌))) h.diag).trans ?_
      exact HoPoint.map_id_arrow_eq _
    show hQ.mapCell hA p _ _ (ι₁ ≫ K' ≫ ι₂) = e
    rw [hQ.mapCell_comp hA p (hy := h.mapPoint_diag (pointSimplex 1 x)),
      hQ.mapCell_comp hA p (hy := h.mapPoint_diag (pointSimplex 1 x)), hK]
    change u ≫ e ≫ v = e
    rw [← Category.assoc, hA.pointEnd_comm u e, Category.assoc, huv, Category.comp_id]
  rcases hv with hv | hv
  · obtain ⟨K, hK, hKe⟩ := loop i hv
    refine ⟨hQ.hcomp le_rfl hik le_rfl hik K (𝟙 _),
      ⟨hQ.hcomp le_rfl hik le_rfl hik (inv K) (𝟙 _), ?_, ?_⟩, ?_⟩
    · rw [hQ.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hQ.hcomp_id]
    · rw [hQ.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hQ.hcomp_id]
    · rw [hQ.imageEnd_hcomp hA p, hKe, hQ.imageEnd_id hA p, Category.comp_id]
  · obtain ⟨K, hK, hKe⟩ := loop k hv
    refine ⟨hQ.hcomp hik le_rfl hik le_rfl (𝟙 _) K,
      ⟨hQ.hcomp hik le_rfl hik le_rfl (𝟙 _) (inv K), ?_, ?_⟩, ?_⟩
    · rw [hQ.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hQ.hcomp_id]
    · rw [hQ.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hQ.hcomp_id]
    · rw [hQ.imageEnd_hcomp hA p, hKe, hQ.imageEnd_id hA p, Category.id_comp]

end IsBasedFibre

end HigherCat.Bridge
