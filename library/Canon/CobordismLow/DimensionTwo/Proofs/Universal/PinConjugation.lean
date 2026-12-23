import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainDescent
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarConjugation

/-!
# Pins over one triangle are conjugate

Two pinned points over one object are joined by an equivalence of the homotopy bicategory, the
pinned edge over the degenerate one.  So the sides of two pinned triangles over one triangle are
conjugate by such equivalences, and what scalars do on the sides of a triangle depends on its
component alone.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_equivalence_of_pins`
* `CobordismLow.DimensionTwo.DualPart.exists_scalars_of_π₀_eq`: scalars on two composable
  1-morphisms pass to those over a triangle in the component of theirs.
-/

universe u t

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- Pinned edges with one image and one pair of pins are equal. -/
theorem edgeOf_eq_of_pins {n m : ℕ} {S : levelPoint (pinned Y) n} {T : levelPoint (pinned Y) m}
    {i j : Fin (n + 1)} {k l : Fin (m + 1)} (hij : i ≤ j) (hkl : k ≤ l)
    (h : edgeOf Y (mapPoint (pinnedι Y) S) i j = edgeOf Y (mapPoint (pinnedι Y) T) k l)
    (hs : levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) S =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋m⦌ k) T)
    (ht : levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) S =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋m⦌ l) T) :
    edgeOf (pinned Y) S i j = edgeOf (pinned Y) T k l := by
  obtain ⟨a₁, a₂⟩ := IsPinned.levelMap_edge_vertex S hij
  obtain ⟨b₁, b₂⟩ := IsPinned.levelMap_edge_vertex T hkl
  refine pinned_point_ext ((IsPinned.mapPoint_edgeOf (pinnedι Y) S i j).trans
    (h.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) T k l).symm)) fun v => ?_
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  fin_cases v
  · exact (congrArg (levelMap · _) e₀).trans (a₁.trans (hs.trans (b₁.symm.trans
      (congrArg (levelMap · _) e₀.symm))))
  · exact (congrArg (levelMap · _) e₁).trans (a₂.trans (ht.trans (b₂.symm.trans
      (congrArg (levelMap · _) e₁.symm))))

/-- A pinned edge over the degenerate edge of an object, from one pin to another. -/
def IsPinPath (y y' : levelPoint (pinned Y) 0) (T : levelPoint (pinned Y) 1) : Prop :=
  mapPoint (pinnedι Y) T = levelMap (SimplexCategory.σ (0 : Fin 1)) (mapPoint (pinnedι Y) y) ∧
    levelMap (SimplexCategory.δ (1 : Fin 2)) T = y ∧ levelMap (SimplexCategory.δ (0 : Fin 2)) T = y'

/-- The pinned edge over a degenerate one is an equivalence between the marks of its pins. -/
theorem exists_equivalence_of_pins {y y' : levelPoint (pinned Y) 0}
    (hy : mapPoint (pinnedι Y) y = mapPoint (pinnedι Y) y')
    {a a' : MarkedBicat (isMarked_pinned hrows hcols)} (ha : markOf (pinnedMark Y) y = a.mark)
    (ha' : markOf (pinnedMark Y) y' = a'.mark) :
    ∃ (p : a ⟶ a') (p' : a' ⟶ a), Nonempty (𝟙 a ≅ p ≫ p') ∧ Nonempty (p' ≫ p ≅ 𝟙 a') ∧
      IsPinPath y y' p.edge ∧ IsPinPath y' y p'.edge := by
  let h := isMarked_pinned hrows hcols
  let x := mapPoint (pinnedι Y) y
  obtain ⟨D, hD, hDv⟩ := exists_pinned_point (levelMap (SimplexCategory.const ⦋4⦌ ⦋0⦌ 0) x)
    ![y, y', y, y', y] fun v => by
      have e : levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ v)
          (levelMap (SimplexCategory.const ⦋4⦌ ⦋0⦌ 0) x) = x :=
        (IsPinned.levelMap_levelMap (Subsingleton.elim _ (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))
          x).trans (levelMap_const_self x)
      fin_cases v <;> refine Eq.trans ?_ e.symm
      exacts [rfl, hy.symm, rfl, hy.symm, rfl]
  have edge : ∀ i j : Fin 5, edgeOf Y (mapPoint (pinnedι Y) D) i j =
      levelMap (SimplexCategory.σ (0 : Fin 1)) x := fun i j => by
    rw [hD]
    exact IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _) x
  obtain ⟨a₁, a₂⟩ := IsPinned.levelMap_edge_vertex D (by decide : (0 : Fin 5) ≤ 1)
  obtain ⟨b₁, b₂⟩ := IsPinned.levelMap_edge_vertex D (by decide : (1 : Fin 5) ≤ 2)
  let p : a ⟶ a' := ⟨edgeOf (pinned Y) D 0 1,
    (congrArg (markOf _) (a₁.trans (hDv 0))).trans ha,
    (congrArg (markOf _) (a₂.trans (hDv 1))).trans ha'⟩
  let p' : a' ⟶ a := ⟨edgeOf (pinned Y) D 1 2,
    (congrArg (markOf _) (b₁.trans (hDv 1))).trans ha',
    (congrArg (markOf _) (b₂.trans (hDv 2))).trans ha⟩
  have m₀ : markAt (pinnedMark Y) D 0 = a.mark := (congrArg (markOf _) (hDv 0)).trans ha
  have m₁ : markAt (pinnedMark Y) D 1 = a'.mark := (congrArg (markOf _) (hDv 1)).trans ha'
  have e₀₂ : edgeOf (pinned Y) D 0 2 = edgeOf (pinned Y) D 0 0 :=
    edgeOf_eq_of_pins (by decide) (by decide) ((edge 0 2).trans (edge 0 0).symm) rfl
      ((hDv 2).trans (hDv 0).symm)
  have e₁₃ : edgeOf (pinned Y) D 1 3 = edgeOf (pinned Y) D 1 1 :=
    edgeOf_eq_of_pins (by decide) (by decide) ((edge 1 3).trans (edge 1 1).symm) rfl
      ((hDv 3).trans (hDv 1).symm)
  have e₂₃ : edgeOf (pinned Y) D 2 3 = edgeOf (pinned Y) D 0 1 :=
    edgeOf_eq_of_pins (by decide) (by decide) ((edge 2 3).trans (edge 0 1).symm)
      ((hDv 2).trans (hDv 0).symm) ((hDv 3).trans (hDv 1).symm)
  let c₁ : h.isPinned.Cell (edgeOf (pinned Y) D 0 2) (compArr p p').edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := p) (g := p') (by decide) (by decide) (𝟙 _) (𝟙 _)
  let d₁ : h.isPinned.Cell (edgeOf (pinned Y) D 0 2) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk e₀₂) ≫ unitCell D 0 m₀
  let c₂ : h.isPinned.Cell (edgeOf (pinned Y) D 1 3) (compArr p' p).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := p') (g := p) (by decide) (by decide) (𝟙 _)
      (eqToHom (congrArg HoPoint.mk e₂₃))
  let d₂ : h.isPinned.Cell (edgeOf (pinned Y) D 1 3) (idArr a').edge :=
    eqToHom (congrArg HoPoint.mk e₁₃) ≫ unitCell D 1 m₁
  have : IsIso c₁ := isIso_bracket _ _
  have : IsIso c₂ := isIso_bracket _ _
  exact ⟨p, p', ⟨isoOfCell ((asIso d₁).symm ≪≫ asIso c₁)⟩,
    ⟨isoOfCell ((asIso c₂).symm ≪≫ asIso d₂)⟩,
    ⟨(IsPinned.mapPoint_edgeOf (pinnedι Y) D 0 1).trans (edge 0 1), a₁.trans (hDv 0),
      a₂.trans (hDv 1)⟩,
    ⟨(IsPinned.mapPoint_edgeOf (pinnedι Y) D 1 2).trans
        ((edge 1 2).trans (congrArg (levelMap _) hy)), b₁.trans (hDv 1), b₂.trans (hDv 2)⟩⟩

/-- The sides of two pinned simplices over one simplex are conjugate by the equivalences of
their pins. -/
theorem exists_conj_iso {n : ℕ} {L M : levelPoint (pinned Y) n}
    (hLM : mapPoint (pinnedι Y) L = mapPoint (pinnedι Y) M) {i j : Fin (n + 1)} (hij : i ≤ j)
    {a b a₀ b₀ : MarkedBicat (isMarked_pinned hrows hcols)} {p : a ⟶ a₀} {q' : b₀ ⟶ b}
    (hp : IsPinPath (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) L)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) M) p.edge)
    (hq : IsPinPath (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) M)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) L) q'.edge)
    {f : a ⟶ b} {f₀ : a₀ ⟶ b₀}
    (α : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L i j) f.edge) [IsIso α]
    (α₀ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) M i j) f₀.edge) [IsIso α₀] :
    Nonempty (f ≅ p ≫ f₀ ≫ q') := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨hp, hp₀, hp₁⟩ := hp
  obtain ⟨hq, hq₀, hq₁⟩ := hq
  let θ : ⦋3⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨![i, i, j, j],
    Fin.monotone_iff_le_succ.2 fun u => by fin_cases u <;> simp [hij]⟩
  have hθ : ∀ u, SimplexCategory.const ⦋0⦌ ⦋3⦌ u ≫ θ =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (![i, i, j, j] u) := fun u => SimplexCategory.const_comp _ θ u
  obtain ⟨S, hS, hSv⟩ := exists_pinned_point (levelMap θ (mapPoint (pinnedι Y) L))
    ![levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) L, levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) M,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) M, levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) L]
    fun u => by
      refine Eq.trans ?_ (IsPinned.levelMap_levelMap (hθ u) _).symm
      fin_cases u
      exacts [(levelMap_mapPoint _ _ L).symm,
        (levelMap_mapPoint _ _ M).symm.trans (congrArg (levelMap _) hLM.symm),
        (levelMap_mapPoint _ _ M).symm.trans (congrArg (levelMap _) hLM.symm),
        (levelMap_mapPoint _ _ L).symm]
  have img : ∀ (u v : Fin 4) (φ : ⦋1⦌ ⟶ ⦋n⦌),
      SimplexCategory.mkOfLe u (u ⊔ v) le_sup_left ≫ θ = φ →
      edgeOf Y (mapPoint (pinnedι Y) S) u v = levelMap φ (mapPoint (pinnedι Y) L) :=
    fun u v φ e => (congrArg (fun z => edgeOf Y z u v) hS).trans (IsPinned.levelMap_levelMap e _)
  have ext3 : ∀ (u v : Fin 4) (φ : ⦋1⦌ ⟶ ⦋n⦌), u ≤ v →
      φ.toOrderHom 0 = ![i, i, j, j] u → φ.toOrderHom 1 = ![i, i, j, j] v →
      SimplexCategory.mkOfLe u (u ⊔ v) le_sup_left ≫ θ = φ := fun u v φ huv e₀ e₁ => by
    ext q : 3
    fin_cases q
    · exact e₀.symm
    · exact (congrArg ![i, i, j, j] (sup_of_le_right huv)).trans e₁.symm
  have eq01 : edgeOf (pinned Y) S 0 1 = p.edge :=
    (edgeOf_eq_of_pins (by decide) (by decide : (0 : Fin 2) ≤ 1)
      ((img 0 1 (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
        (ext3 0 1 _ (by decide) rfl rfl)).trans
        ((IsPinned.levelMap_levelMap rfl _).symm.trans
          ((congrArg (levelMap _) (levelMap_mapPoint _ _ L)).trans
            (hp.symm.trans (edgeOf_self _).symm))))
      ((hSv 0).trans (hp₀.symm.trans (congrArg (levelMap · p.edge) (by decide))))
      ((hSv 1).trans (hp₁.symm.trans (congrArg (levelMap · p.edge) (by decide))))).trans
      (edgeOf_self _)
  have eq23 : edgeOf (pinned Y) S 2 3 = q'.edge :=
    (edgeOf_eq_of_pins (by decide) (by decide : (0 : Fin 2) ≤ 1)
      ((img 2 3 (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ j)
        (ext3 2 3 _ (by decide) rfl rfl)).trans
        ((IsPinned.levelMap_levelMap rfl _).symm.trans
          ((congrArg (levelMap _) ((congrArg (levelMap _) hLM).trans
            (levelMap_mapPoint _ _ M))).trans (hq.symm.trans (edgeOf_self _).symm))))
      ((hSv 2).trans (hq₀.symm.trans (congrArg (levelMap · q'.edge) (by decide))))
      ((hSv 3).trans (hq₁.symm.trans (congrArg (levelMap · q'.edge) (by decide))))).trans
      (edgeOf_self _)
  have main : ∀ (u v : Fin 4) (K : levelPoint (pinned Y) n), u ≤ v →
      ![i, i, j, j] u = i → ![i, i, j, j] v = j →
      mapPoint (pinnedι Y) L = mapPoint (pinnedι Y) K →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ u) S =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) K →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) S =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) K →
      edgeOf (pinned Y) S u v = edgeOf (pinned Y) K i j := fun u v K huv hu hv hK h₀ h₁ =>
    edgeOf_eq_of_pins huv hij
      ((img u v (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left)
        (ext3 u v _ huv hu.symm ((sup_of_le_right hij).trans hv.symm))).trans
        (congrArg (levelMap _) hK)) h₀ h₁
  let A : h.isPinned.Cell (edgeOf (pinned Y) S 1 2) f₀.edge :=
    eqToHom (congrArg HoPoint.mk (main 1 2 M (by decide) rfl rfl hLM (hSv 1) (hSv 2))) ≫ α₀
  let P : h.isPinned.Cell (edgeOf (pinned Y) S 0 1) p.edge := eqToHom (congrArg HoPoint.mk eq01)
  let Q : h.isPinned.Cell (edgeOf (pinned Y) S 2 3) q'.edge := eqToHom (congrArg HoPoint.mk eq23)
  let R : h.isPinned.Cell (edgeOf (pinned Y) S 1 3) (compArr f₀ q').edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := f₀) (g := q') (by decide) (by decide) A Q
  have : IsIso R := isIso_bracket A Q
  let E : h.isPinned.Cell (edgeOf (pinned Y) S 0 3) (compArr p (compArr f₀ q')).edge :=
    bracket (i := 0) (j := 1) (k := 3) (f := p) (g := compArr f₀ q') (by decide) (by decide) P R
  have : IsIso E := isIso_bracket P R
  let F : h.isPinned.Cell (edgeOf (pinned Y) S 0 3) f.edge :=
    eqToHom (congrArg HoPoint.mk (main 0 3 L (by decide) rfl rfl rfl (hSv 0) (hSv 3))) ≫ α
  exact ⟨isoOfCell ((asIso F).symm ≪≫ asIso E)⟩

variable (hrows hcols) in
/-- **Scalars depend on the component of the triangle.**  When scalars act surjectively on a
1-morphism and detect the identity on a second one, some scalars do so on the sides of every
pinned triangle over a triangle in the component of their composition. -/
theorem exists_scalars_of_π₀_eq {a b c a₀ b₀ c₀ : MarkedBicat (isMarked_pinned hrows hcols)}
    {f₀ : a₀ ⟶ b₀} {g₀ : b₀ ⟶ c₀} {L : levelPoint (pinned Y) 2} {f : a ⟶ b} {g : b ⟶ c}
    (α : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 0 1) f.edge) [IsIso α]
    (β : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 1 2) g.edge) [IsIso β]
    (hπ : SSet.π₀.mk (mapPoint (pinnedι Y) L) =
      SSet.π₀.mk (mapPoint (pinnedι Y) (filler f₀ g₀)))
    {M : Type t} (r : M → (𝟙 b₀ ⟶ 𝟙 b₀))
    (hf : Function.Surjective fun m => Bicategory.idEndActRight (r m) (𝟙 f₀))
    (hg : ∀ m, Bicategory.idEndAct (r m) (𝟙 g₀) = 𝟙 g₀ → r m = 𝟙 _) :
    ∃ r' : M → (𝟙 b ⟶ 𝟙 b),
      (Function.Surjective fun m => Bicategory.idEndActRight (r' m) (𝟙 f)) ∧
        ∀ m, Bicategory.idEndAct (r' m) (𝟙 g) = 𝟙 g → r' m = 𝟙 _ := by
  let h := isMarked_pinned hrows hcols
  have := (hrows (op ⦋2⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i₀⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK)
    (p := ⟨mapPoint (pinnedι Y) (filler f₀ g₀)⟩) (q := ⟨mapPoint (pinnedι Y) L⟩) hπ.symm
  obtain ⟨T, -, -, -, hT, hTπ⟩ :=
    exists_pinned_transport hrows hcols (filler f₀ g₀) (HoPoint.arrow i₀.hom) rfl
  replace hT : mapPoint (pinnedι Y) L = mapPoint (pinnedι Y) T := hT.symm
  have side : ∀ u v : Fin 3, Nonempty ((⟨edgeOf (pinned Y) T u v⟩ : HoPoint (h.isPinned.segal 1))
      ≅ ⟨edgeOf (pinned Y) (filler f₀ g₀) u v⟩) := fun u v =>
    HoPoint.nonempty_iso_of_π₀_eq (IsMarked.π₀_levelMap_eq _ hTπ)
  let α₀ : h.isPinned.Cell (edgeOf (pinned Y) T 0 1) f₀.edge :=
    ((side 0 1).some ≪≫ fillerFirst f₀ g₀).hom
  let β₀ : h.isPinned.Cell (edgeOf (pinned Y) T 1 2) g₀.edge :=
    ((side 1 2).some ≪≫ fillerSecond f₀ g₀).hom
  let pin := fun (K : levelPoint (pinned Y) 2) (u : Fin 3) =>
    levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) K
  have hpin : ∀ u, mapPoint (pinnedι Y) (pin L u) = mapPoint (pinnedι Y) (pin T u) := fun u =>
    (levelMap_mapPoint _ _ L).symm.trans
      ((congrArg (levelMap _) hT).trans (levelMap_mapPoint _ _ T))
  obtain ⟨hma, hmb⟩ := markAt_eq_of_cell (h := h) (by decide : (0 : Fin 3) ≤ 1) α
  obtain ⟨-, hmc⟩ := markAt_eq_of_cell (h := h) (by decide : (1 : Fin 3) ≤ 2) β
  obtain ⟨hma₀, hmb₀⟩ := markAt_eq_of_cell (h := h) (by decide : (0 : Fin 3) ≤ 1) α₀
  obtain ⟨-, hmc₀⟩ := markAt_eq_of_cell (h := h) (by decide : (1 : Fin 3) ≤ 2) β₀
  obtain ⟨p, p', ⟨i⟩, ⟨j⟩, hp, -⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) (hpin 0) hma hma₀
  obtain ⟨q, q', ⟨k⟩, ⟨l⟩, hq, hq'⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) (hpin 1) hmb hmb₀
  obtain ⟨o, o', ⟨i₂⟩, ⟨j₂⟩, -, ho'⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) (hpin 2) hmc hmc₀
  obtain ⟨e⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) hT (by decide : (0 : Fin 3) ≤ 1)
      (f := f) (f₀ := f₀) hp hq' α α₀
  obtain ⟨e'⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) hT (by decide : (1 : Fin 3) ≤ 2)
      (f := g) (f₀ := g₀) hq ho' β β₀
  exact Bicategory.exists_scalars_of_conj i j k l i₂ j₂ e e' r hf hg

end CobordismLow.DimensionTwo.DualPart
