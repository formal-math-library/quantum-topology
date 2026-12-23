/-
Held morphisms go on over small columns apart from the disc of a window.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.FoamCategories.Ball.Proofs.HeldLayered.HeldDrawing
import Canon.FoamCategories.Ball.Proofs.LocalMapsCarriers
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SmallColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PairStretch

/-!
# Held morphisms over columns apart

Over a small elementary column apart from the disc of a window the value is its one local morphism.
In suitable drawings the tangle maps of the disc pass it: after it the same pieces make a tangle
map, and in front of it there is one morphism, the same for both surfaces.  The power of the root
value is a property of the pieces, so what was held stays held.

## Main definitions

* `FloerLinks.LocalMaps.IsPieceLocal`, `HasPowerLocality`: a property, resp. the power, is
  that of the pieces.
* `FloerLinks.LocalMaps.PassesDisc`: tangle maps in the disc pass a morphism.
* `FloerLinks.LocalMaps.HasApartPassing`: local morphisms of columns apart are passed.

## Main results

* `FloerLinks.LocalMaps.exists_small_isRigidColumn`: small elementary columns are rigid.
* `FloerLinks.LocalMaps.hasApartHeldBy`, `hasApartHeld`: **held morphisms go on over small
  columns apart.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

/-- Whether a map made of pieces has the property depends on the pieces alone, not on what lies
outside the disc. -/
def IsPieceLocal {N : ℕ} (P : MapProperty N) : Prop :=
  ∀ {D D' E E' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ} {d e : ℤ}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    {F : GradedChainMap N E E' d}, TouchesRimAtEnds D U → TouchesRimAtEnds D' U →
    TouchesRimAtEnds E U → TouchesRimAtEnds E' U → AgreeOutside D D' U m →
    AgreeOutside E E' U m' → SameInside D E U m m' → SameInside D' E' U m m' →
    IsLocalMapWith U m tf f → IsLocalMapWith U m' tf F → P m e f → P m' e F

/-- Whether a map made of pieces has the power that a degree fixes depends on the pieces alone,
not on what lies outside the disc. -/
def HasPowerLocality (N : ℕ) : Prop := IsPieceLocal (powerNormal N)

/-- The tangle maps in the disc from `E` to `A` pass `χ` behind them, becoming the maps of the
same pieces from `E₂` to `B`, and `ε` in front. -/
def PassesDisc (N : ℕ) (U : Set (ℝ × ℝ)) (m m₂ : ℕ) {E A E₂ B : GlFoam.DrawnDiagram}
    (ε : (⟨E⟩ : FoamKom N) ⟶ ⟨E₂⟩) (χ : (⟨A⟩ : FoamKom N) ⟶ ⟨B⟩) : Prop :=
  ∀ (d : ℤ) (f : GradedChainMap N E A d) (tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)),
    IsLocalMapWith U m tf f → TangleMaps.IsTangleTerms E A U m tf d →
    ∃ g : GradedChainMap N E₂ B d, IsLocalMapWith U m₂ tf g ∧
      FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := ⟨A⟩) f ≫ χ =
        ε ≫ FoamKom.homMk (X := (⟨E₂⟩ : FoamKom N)) (Y := ⟨B⟩) g

/-- For a local morphism of a small elementary column apart from the disc of twins, and a drawing
of a link that is that of the first outside their disc, there are twins after it, the ends on the
rim following the surface, a local morphism of the other surface, and one morphism past which, in
front, the tangle maps of the disc from that drawing take both. -/
def HasApartPassing (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {G G' : Canon.LinkCobordism L₀ L₁}, G.IsFine → G'.IsFine →
    ∀ {c : ℝ × ℝ} {r a b : ℝ}, G.IsWindow c r a b → G'.IsWindow c r a b →
    AgreeOff G G' c r (Icc a b) →
    ∃ δ > 0, ∀ {s t : ℝ} {x : ℝ × ℝ} {r' : ℝ} {k : ℤ}, a ≤ s → t ≤ b →
      Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSmallColumn δ 0 x r' s t → G'.IsSmallColumn δ 0 x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (Canon.roundDisc c r) ∧
        G'.IsGenericOver τ (Canon.roundDisc c r)) →
      ∀ {X X' Y Y' : Canon.DrawnDiagram} {A : Drawn X.link} {A' : Drawn X'.link}
        {M : Canon.Link} {E : Drawn M} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ},
        G.IsSliceAt s X.link → G'.IsSliceAt s X'.link → G.IsSliceAt t Y.link →
        G'.IsSliceAt t Y'.link →
        IsTwin c r A A' o ρ m → AgreeOutside E.diagram A.diagram (Canon.roundDisc o ρ) m →
        (∀ i : Fin E.diagram.numCrossings, m ≤ (i : ℕ) →
          FoamCat.corners E.diagram i ⊆ interior (Canon.roundDisc o ρ)) →
        M.IsGeneric → M.AgreesOn X.link (Canon.openRoundDisc c r)ᶜ →
        E.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
        EqOn E.chart A.chart (Canon.openRoundDisc o ρ)ᶜ →
        ∀ (K : G.ColumnCut x r' s t X.drawing Y.drawing)
          (K' : G'.ColumnCut x r' s t X'.drawing Y'.drawing) {ψ : obj N X ⟶ obj N Y},
          loc N K k ψ →
          ∃ (B : Drawn Y.link) (B' : Drawn Y'.link) (E₂ : GlFoam.DrawnDiagram) (m₂ : ℕ)
            (ε : E.kom N ⟶ ⟨E₂⟩) (χ : A.kom N ⟶ B.kom N) (χ' : A'.kom N ⟶ B'.kom N)
            (ψ' : obj N X' ⟶ obj N Y') (α : (drawn X).kom N ⟶ A.kom N)
            (α' : (drawn X').kom N ⟶ A'.kom N) (β : (drawn Y).kom N ⟶ B.kom N)
            (β' : (drawn Y').kom N ⟶ B'.kom N),
            IsTwin c r B B' o ρ m₂ ∧
            (∀ (n : ℕ) (l : Fin n → Canon.PictureEnd), X.link.IsRimList c r l →
              ∃ l' : Fin n → Canon.PictureEnd, Y.link.IsRimList c r l' ∧
                G.IsRimMotion c r s t l l' ∧
                ∀ j, B.chart (A.chart.symm (planeProj (l j).1)) = planeProj (l' j).1) ∧
            SameInside E.diagram E₂ (Canon.roundDisc o ρ) m m₂ ∧
            SameInside A.diagram B.diagram (Canon.roundDisc o ρ) m m₂ ∧
            SameInside A'.diagram B'.diagram (Canon.roundDisc o ρ) m m₂ ∧
            AgreeOutside E₂ B.diagram (Canon.roundDisc o ρ) m₂ ∧
            TouchesRimAtEnds E₂ (Canon.roundDisc o ρ) ∧
            loc N K' k ψ' ∧
            IsComparison (drawn X) A α ∧ IsComparison (drawn X') A' α' ∧
            IsComparison (drawn Y) B β ∧ IsComparison (drawn Y') B' β' ∧
            ψ ≫ β = α ≫ χ ∧ ψ' ≫ β' = α' ≫ χ' ∧
            PassesDisc N (Canon.roundDisc o ρ) m m₂ (E := E.diagram) (A := A.diagram)
              (B := B.diagram) ε χ ∧
            PassesDisc N (Canon.roundDisc o ρ) m m₂ (E := E.diagram) (A := A'.diagram)
              (B := B'.diagram) ε χ'

variable {N : ℕ} {L₀ L₁ : Canon.Link}

/-- The crossings inside of a diagram with one inside have the corners of those of the other. -/
theorem corners_subset_of_sameInside {D E : GlFoam.DrawnDiagram} {U R : Set (ℝ × ℝ)} {m m' : ℕ}
    (hin : SameInside D E U m m')
    (h : ∀ i : Fin D.numCrossings, m ≤ (i : ℕ) → FoamCat.corners D i ⊆ R) :
    ∀ i : Fin E.numCrossings, m' ≤ (i : ℕ) → FoamCat.corners E i ⊆ R := by
  intro i hi
  obtain ⟨-, hn, hix⟩ := hin
  have hj : (i : ℕ) + m - m' < D.numCrossings := by
    have := i.isLt
    omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hix ⟨_, hj⟩ i (by simp only; omega) (by simp only; omega)
  refine Subset.trans (Eq.subset ?_) (h ⟨_, hj⟩ (by simp only; omega))
  simp only [FoamCat.corners, h₁, h₂, h₃, h₄]

/-- **Small elementary columns of a fine surface are rigid.** -/
theorem exists_small_isRigidColumn (hMR : HasMorseRigidity N) (hVR : HasWindowRigidity N)
    {T : Canon.LinkCobordism L₀ L₁} (hT : T.IsFine) :
    ∃ δ > 0, ∀ {x : ℝ × ℝ} {r s t : ℝ} {k : ℤ}, T.IsSmallColumn δ 0 x r s t →
      T.IsElementaryColumn x r s t k → ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt s X.link →
        T.IsSliceAt t Y.link → ∀ K : T.ColumnCut x r s t X.drawing Y.drawing,
          IsRigidColumn N K k := by
  obtain ⟨δ, hδ, h⟩ := hT.exists_small_morseTangles
  refine ⟨δ, hδ, fun {x r s t k} hsm hel {X Y} hX hY K => ?_⟩
  rcases hel.kind with ⟨rfl, hI⟩ | ⟨hM, -⟩
  · exact hVR hel.toIsColumn hI (.inl hT) hX hY K
  · obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
    exact hMR hel.toIsColumn
      ((h hsm).resolve_left (fun hreg => hreg p hp.1 hp.2.2 hnd.1) hel) hX hY K

/-- **Morphisms held with properties of the pieces go on over small columns apart.** -/
theorem hasApartHeldBy (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (he : ColumnRule.HasEventMaps (obj N) (loc N)) (hMR : HasMorseRigidity N)
    (hVR : HasWindowRigidity N) {P P' : MapProperty N} (hP : IsPieceLocal P)
    (hP' : IsPieceLocal P') (hO : HasApartPassing N) : HasApartHeldBy N P P' := by
  intro L₀ L₁ G G' hG hG' c r a b hp
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hclosed := isLocalClosed hC hL hA hT hasCarriers hR
  have hΘ := ColumnRule.isLawful_theory hlaw
  have hE := ColumnRule.hasSmallValues_theory hlaw he hG
  have hE' := ColumnRule.hasSmallValues_theory hlaw he hG'
  obtain ⟨δ₁, hδ₁, hpass⟩ := hO hG hG' hp.isWindow.1 hp.isWindow.2 (hp.agreeOff _)
  obtain ⟨δ₂, hδ₂, hrig'⟩ := exists_small_isRigidColumn hMR hVR hG'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {s t x r' k} has htb hdisj hel hel' hsm hsm' hgen
    {U X X' A₀ o ρ m₀ e e' φ φ'} hU hdisc₀ hfit hplain hs hs' hheld => ?_⟩
  obtain ⟨A, A', E, m, μ, f, f', α, α', htw, hfollow₀, hin, hag, hrimE, hf,
    hfp, hf', hfp', hα, hα', hφ, hφ'⟩ := hheld
  obtain ⟨M, Ed, r₀, hM, hr₀, hr₀r, hMX, rfl, hdiscE, heqE⟩ := exists_drawn_held hp.isWindow.1 has
    (hel.toIsColumn.lt.le.trans htb) (hgen s (left_mem_Icc.2 hel.toIsColumn.lt.le)).1 hU hs
    hfollow₀ htw.radius_pos hdisc₀ htw.chart_disc hfit hplain hag hin
  obtain ⟨n, l₀, l, hl₀, hl, hrim, hch⟩ := hfollow₀
  obtain ⟨-, tf, hftf, hterms⟩ := hf
  obtain ⟨-, tf', hftf', hterms'⟩ := hf'
  have hcol := hel.toIsColumn
  have hcol' := hel'.toIsColumn
  obtain ⟨Y, hY⟩ :=
    exists_drawnDiagram (T := G) (hcol.subset (right_mem_Icc.2 hcol.lt.le)) hcol.generic_end
  obtain ⟨Y', hY'⟩ :=
    exists_drawnDiagram (T := G') (hcol'.subset (right_mem_Icc.2 hcol'.lt.le)) hcol'.generic_end
  obtain ⟨K⟩ := hcol.exists_columnCut hs hY X.drawing Y.drawing
  obtain ⟨K'⟩ := hcol'.exists_columnCut hs' hY' X'.drawing Y'.drawing
  obtain ⟨η, hη, hloc⟩ :=
    ColumnRule.exists_loc_of_isElementaryColumn hlaw hclosed hG hel hs hY K
  obtain ⟨η', hη', hloc'⟩ :=
    ColumnRule.exists_loc_of_isElementaryColumn hlaw hclosed hG' hel' hs' hY' K'
  obtain ⟨ψ, hψ⟩ := hE η 0 hη s t X Y hcol.lt.le (fun _ => hcol.subset) hs hY
  obtain ⟨ψ₁, hψ₁⟩ := hE' η' 0 hη' s t X' Y' hcol'.lt.le (fun _ => hcol'.subset) hs' hY'
  obtain ⟨B, B', E₂, m₂, ε, χ, χ', ψ', α₁, α₁', β, β', htw', hfollow, hinE, hinA, hinA', hagE₂,
    hrimE₂, hψ', hα₁, hα₁', hβ, hβ', hχ, hχ', hpassA, hpassA'⟩ :=
    hpass has htb hdisj hel hel' (hsm.mono (min_le_left _ _) le_rfl)
      (hsm'.mono (min_le_left _ _) le_rfl) hgen hs hs' hY hY' htw hag
      (corners_subset_of_sameInside hin hplain) hM
      (hMX.mono (openRoundDisc_compl_subset hr₀ hr₀r)) hdiscE heqE K K' (hloc ψ hψ)
  obtain rfl := hC.unique X.drawing.generic hα hα₁
  obtain rfl := hC.unique X'.drawing.generic hα' hα₁'
  -- the local morphism of the other surface is its value
  obtain rfl : ψ₁ = ψ' := eq_of_isRigidColumn hC hcol' hs' hY'
    (hrig' (hsm'.mono (min_le_right _ _) le_rfl) hel' hs' hY' K') (hloc' ψ₁ hψ₁) hψ'
  obtain ⟨g, hgtf, eg⟩ := hpassA _ f tf hftf hterms
  obtain ⟨g', hgtf', eg'⟩ := hpassA' _ f' tf' hftf' hterms'
  have hag' : AgreeOutside Ed.diagram A'.diagram (Canon.roundDisc o ρ) m := hag.trans htw.agree
  have hagE₂' : AgreeOutside E₂ B'.diagram (Canon.roundDisc o ρ) m₂ := hagE₂.trans htw'.agree
  obtain ⟨l', hl', hrim', hch'⟩ := hfollow n l hl
  refine ⟨Y, Y', ψ, ψ₁, hψ.mono fun _ _ _ _ _ => trivial, hψ₁.mono fun _ _ _ _ _ => trivial,
    B, B', E₂, m₂, μ ≫ ε, g, g', β, β', htw',
    ⟨n, l₀, l', hl₀, hl', hrim.trans hrim' has hcol.lt.le, fun j => ?_⟩,
    TangleMaps.sameInside_trans hin hinE, hagE₂, hrimE₂,
    .of_sameInside hagE₂ hinE hinA hterms hgtf,
    hP hrimE htw.rim hrimE₂ htw'.rim hag hagE₂ hinE hinA hftf hgtf hfp,
    .of_sameInside hagE₂' hinE hinA' hterms' hgtf',
    hP' hrimE htw.rim' hrimE₂ htw'.rim' hag' hagE₂' hinE hinA' hftf' hgtf' hfp', hβ, hβ', ?_, ?_⟩
  · rw [← hch' j, ← hch j, Homeomorph.symm_apply_apply]
  · rw [Category.assoc, hχ, ← Category.assoc, hφ, Category.assoc, eg, ← Category.assoc]
  · rw [Category.assoc, hχ', ← Category.assoc, hφ', Category.assoc, eg', ← Category.assoc]

/-- **Held morphisms go on over small columns apart.** -/
theorem hasApartHeld (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (he : ColumnRule.HasEventMaps (obj N) (loc N)) (hMR : HasMorseRigidity N)
    (hVR : HasWindowRigidity N) (hP : HasPowerLocality N) (hO : HasApartPassing N) :
    HasApartHeld N := fun hG hG' =>
  hasApartHeldBy hC hL hA hT hR he hMR hVR (P := powerNormal N) (P' := powerNormal N) hP hP hO
    hG hG'

end FloerLinks.LocalMaps

end
