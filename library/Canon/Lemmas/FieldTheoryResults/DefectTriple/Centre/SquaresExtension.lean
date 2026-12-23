/-
Families on the squares of arrows from families on the arrows out of each object.
-/
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CompactObjects.LastVertexSlice
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Squares

/-!
# Families on squares of arrows

Let families be given on the arrows out of each object, over a base that only sees the targets,
and on all arrows over a simplicial subset of the parameters, such that a boundary of such
families whose last one is the given one fills.  Then a family on the squares of arrows extends
all of them: on a square with constant start it is the given value at the diagonal.  The proof is
by induction on the simplices of starts: the cells over a degenerate simplex retract onto lower
cells and those over a nondegenerate one onto the arrows out of its last vertex, by homotopies
with invertible components.

## Main results

* `FieldTheoryResults.DefectTriple.Squares.exists_family_on_squares`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.Squares

open InfinityCat.LocalizationExistence (isInvertibleEdge_app)

variable {C D P X S : SSet.{u}} {F : C ⟶ D} {m n : ℕ}

/-! ### Gluing and retractions -/

/-- Maps out of a family of simplices of a larger part glue to a map that extends one on a
part, if they agree there and with each other outside. -/
theorem exists_desc_family {B : SSet.{u}} {ι : Type*} {W : ι → SSet.{u}} (A A' : B.Subcomplex)
    (hAA' : A ≤ A') (w : ∀ i, W i ⟶ B) (f : (A : SSet.{u}) ⟶ X) (g : ∀ i, W i ⟶ X)
    (hw : ∀ i d (a : (W i).obj d), (w i).app d a ∈ A'.obj d)
    (hcov : ∀ d, ∀ x ∈ A'.obj d, x ∉ A.obj d → ∃ i, ∃ a : (W i).obj d, (w i).app d a = x)
    (hA : ∀ i d (a : (W i).obj d) (h : (w i).app d a ∈ A.obj d),
      (g i).app d a = f.app d ⟨_, h⟩)
    (hout : ∀ i j d (a : (W i).obj d) (b : (W j).obj d), (w i).app d a = (w j).app d b →
      (w i).app d a ∉ A.obj d → (g i).app d a = (g j).app d b) :
    ∃ f' : (A' : SSet.{u}) ⟶ X, Subcomplex.homOfLE hAA' ≫ f' = f ∧
      ∀ i d (a : (W i).obj d), f'.app d ⟨_, hw i d a⟩ = (g i).app d a := by
  classical
  let val : ∀ d, (A' : SSet.{u}).obj d → X.obj d := fun d x =>
    if h : x.1 ∈ A.obj d then f.app d ⟨x.1, h⟩
    else (g (hcov d x.1 x.2 h).choose).app d (hcov d x.1 x.2 h).choose_spec.choose
  have hpos : ∀ d x (h : x.1 ∈ A.obj d), val d x = f.app d ⟨x.1, h⟩ := fun d x h => dif_pos h
  have hval : ∀ i d (a : (W i).obj d), val d ⟨_, hw i d a⟩ = (g i).app d a := fun i d a => by
    by_cases h : (w i).app d a ∈ A.obj d
    · exact (hpos d ⟨_, hw i d a⟩ h).trans (hA i d a h).symm
    · refine (dif_neg h).trans ?_
      exact (hout i _ d a _ (hcov d _ (hw i d a) h).choose_spec.choose_spec.symm h).symm
  refine ⟨{ app := fun d => ↾(val d), naturality := fun d d' θ => ?_ }, ?_, hval⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change val d' _ = X.map θ (val d x)
    by_cases h : x.1 ∈ A.obj d
    · rw [hpos d x h]
      exact (hpos d' ((A' : SSet.{u}).map θ x) (A.map θ h)).trans
        (NatTrans.naturality_apply f θ ⟨x.1, h⟩)
    · obtain ⟨i, a, ha⟩ := hcov d x.1 x.2 h
      obtain rfl : x = ⟨_, hw i d a⟩ := Subtype.ext ha.symm
      rw [hval i d a]
      refine (congrArg (val d') (Subtype.ext ?_)).trans
        ((hval i d' ((W i).map θ a)).trans (NatTrans.naturality_apply (g i) θ a))
      exact (NatTrans.naturality_apply (w i) θ a).symm
  · ext d x
    exact hpos d ⟨x.1, hAA' d x.2⟩ x.2

/-- A family extends from a part with all vertices along a homotopy with invertible components
that retracts onto where it is given. -/
theorem exists_extension_of_retraction [Quasicategory S] {p : X ⟶ S} [InnerFibration p]
    {B : SSet.{u}} (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj _) (b : B ⟶ S)
    (H : B ⊗ Δ[1] ⟶ B) (hH₁ : ι₁ ≫ H = 𝟙 B) (hHb : H ≫ b = fst _ _ ≫ b)
    (HA : (A : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u})) (hHA : HA ≫ A.ι = A.ι ▷ Δ[1] ≫ H)
    (Φ : (A : SSet.{u}) ⟶ X) (hΦ : Φ ≫ p = A.ι ≫ b) (a : B ⟶ X) (hap : a ≫ p = b)
    (haΦ : A.ι ≫ a = ι₀ ≫ HA ≫ Φ)
    (hinv : ∀ k : (A : SSet.{u}) _⦋0⦌, X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ HA ≫ Φ))) :
    ∃ G : B ⟶ X, A.ι ≫ G = Φ ∧ G ≫ p = b := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨G, hG, -, hGp, -⟩ := exists_coCartesian_homotopy_extension (p := p) A (HA ≫ Φ) a
    (fst _ _ ≫ b) haΦ.symm
    (by rw [Category.assoc, hΦ, reassoc_of% hHA, hHb, whiskerRight_fst_assoc])
    (by rw [hap, ι₀_fst_assoc])
    (fun k => by
      obtain ⟨I⟩ := hinv k
      exact isCoCartesianEdge_of_isInvertibleEdge ‹_› (Edge.mk' _) ⟨I.ofEq rfl⟩)
    (fun k hk => absurd (hA k) hk)
  refine ⟨ι₁ ≫ G, ?_, by rw [Category.assoc, hGp, ι₁_fst_assoc]⟩
  have e : ι₁ ≫ HA = 𝟙 (A : SSet.{u}) := by
    rw [← cancel_mono A.ι, Category.assoc, hHA, ι₁_comp_assoc, hH₁, Category.comp_id,
      Category.id_comp]
  rw [← ι₁_comp_assoc, hG, ← Category.assoc, e, Category.id_comp]

/-! ### Moving cells -/

/-- The cells over `τ` moved along a homotopy of simplices over `τ'`. -/
def moveCells {τ : (Δ[m] : SSet.{u}) ⟶ C} {τ' : (Δ[n] : SSet.{u}) ⟶ C}
    (φ : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m]) (h : φ ≫ τ = fst _ _ ≫ τ') :
    cells F τ ⊗ Δ[1] ⟶ cells F τ' where
  app k := ↾fun x => ⟨⟨(lift (lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm x.2) ≫ φ)
      (snd _ _)) ▷ Δ[1] ≫ x.1.1.1, x.1.1.2⟩, by
    constructor
    · rw [ι₀_comp_assoc, x.1.2.1, lift_fst_assoc, Category.assoc, reassoc_of% h, lift_fst_assoc]
    · rw [ι₁_comp_assoc, x.1.2.2, lift_snd_assoc]⟩
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => altSlice.obj_ext ?_ rfl
    change (lift (lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map θ x.2))
        ≫ φ) (snd _ _)) ▷ Δ[1] ≫ (_ ◁ _) ▷ Δ[1] ≫ _ = _
    refine Eq.trans (congrArg (fun w => lift (lift (fst _ _) (snd _ _ ≫ w) ≫ φ) (snd _ _) ▷ Δ[1] ≫
      (_ ◁ _) ▷ Δ[1] ≫ _) (SSet.yonedaEquiv_symm_naturality_left θ.unop x.2).symm) ?_
    ext d ⟨⟨a, b⟩, t⟩
    rfl

theorem moveCells_forget {τ : (Δ[m] : SSet.{u}) ⟶ C} {τ' : (Δ[n] : SSet.{u}) ⟶ C}
    (φ : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m]) (h : φ ≫ τ = fst _ _ ≫ τ') :
    moveCells (F := F) φ h ≫ altSlice.forget _ = fst _ _ ≫ altSlice.forget _ :=
  rfl

/-- An end of the moved cells is the restriction along the end of the homotopy. -/
theorem end_moveCells {τ : (Δ[m] : SSet.{u}) ⟶ C} {τ' : (Δ[n] : SSet.{u}) ⟶ C}
    (φ : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m]) (h : φ ≫ τ = fst _ _ ≫ τ') (i : Fin 2)
    (g : (Δ[n] : SSet.{u}) ⟶ Δ[m])
    (hg : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ φ = g) (hgτ : g ≫ τ = τ') :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ moveCells (F := F) φ h =
      cellsMap F g hgτ := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
  refine Eq.trans ?_ (cellsMap_app g hgτ c).symm
  subst hg
  refine Prod.ext ?_ rfl
  ext d ⟨⟨a, b⟩, t⟩
  rfl

/-- Moving restricted cells. -/
theorem moveCells_cellsMap {l : ℕ} {τ : (Δ[n] : SSet.{u}) ⟶ C} {σ : (Δ[l] : SSet.{u}) ⟶ C}
    (φ : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n]) (h : φ ≫ τ = fst _ _ ≫ τ)
    (g : (Δ[n] : SSet.{u}) ⟶ Δ[l]) (hg : g ≫ σ = τ) (ψ : (Δ[l] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[l])
    (hψ : ψ ≫ σ = fst _ _ ≫ σ) (e : g ▷ Δ[1] ≫ ψ = φ ≫ g) :
    cellsMap F g hg ▷ Δ[1] ≫ moveCells φ h = moveCells ψ hψ ≫ cellsMap F g hg := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  obtain ⟨c, t⟩ := x
  have h₁ : ((moveCells (F := F) φ h).app k ((cellsMap F g hg).app k c, t)).1 =
      ((lift (lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm t) ≫ φ) (snd _ _)) ▷ Δ[1] ≫
        ((cellsMap F g hg).app k c).1.1, ((cellsMap F g hg).app k c).1.2) := rfl
  refine h₁.trans (Eq.trans ?_ (cellsMap_app g hg _).symm)
  refine Prod.ext ?_ (congrArg Prod.snd (cellsMap_app g hg c) :)
  refine (congrArg (_ ▷ Δ[1] ≫ ·) (congrArg Prod.fst (cellsMap_app g hg c))).trans ?_
  ext d ⟨⟨a, b⟩, s⟩
  exact congrArg (fun z => c.1.1.app d ((z, b), s)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app e.symm d)
    ((a, (SSet.yonedaEquiv.symm t).app d b) : ((Δ[n] : SSet.{u}) ⊗ Δ[1]).obj d))

/-! ### Retractions of cells -/

/-- The homotopy of simplices from a monotone self-map below the identity to the identity. -/
def shrink (d : Fin (n + 1) →o Fin (n + 1)) (hd : ∀ x, d x ≤ x) :
    (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] :=
  mapOfPair ⟨fun x => if x.2 = 0 then d x.1 else x.1, fun x y hxy => by
    dsimp
    split_ifs with h h' h'
    · exact d.monotone hxy.1
    · exact (hd _).trans hxy.1
    · exact absurd (le_antisymm (h' ▸ hxy.2) (Fin.zero_le _)) h
    · exact hxy.1⟩

theorem shrink_apply (d : Fin (n + 1) →o Fin (n + 1)) (hd : ∀ x, d x ≤ x) {k : ℕ}
    (z : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) _⦋k⦌) (i : Fin (k + 1)) :
    (shrink d hd).app _ z i = if z.2 i = 0 then d (z.1 i) else z.1 i :=
  rfl

/-- A degenerate simplex has a core through which all its presentations as a degeneracy
factor. -/
theorem exists_core (τ : (Δ[n] : SSet.{u}) ⟶ C)
    (hτ : ∃ m, m < n ∧ ∃ (g : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (τ' : (Δ[m] : SSet.{u}) ⟶ C),
      g ≫ τ' = τ) :
    ∃ k, k < n ∧ ∃ (s : ⦋n⦌ ⟶ ⦋k⦌) (σ₀ : (Δ[k] : SSet.{u}) ⟶ C),
      Function.Surjective s.toOrderHom ∧ SSet.stdSimplex.map s ≫ σ₀ = τ ∧
      ∀ (l : ℕ) (θ : ⦋n⦌ ⟶ ⦋l⦌) (σ : (Δ[l] : SSet.{u}) ⟶ C), SSet.stdSimplex.map θ ≫ σ = τ →
        ∀ x y, θ.toOrderHom x = θ.toOrderHom y → s.toOrderHom x = s.toOrderHom y := by
  obtain ⟨k, s, hs, y, hy⟩ := C.exists_nonDegenerate (SSet.yonedaEquiv τ)
  have hτs : SSet.stdSimplex.map s ≫ SSet.yonedaEquiv.symm y.1 = τ := by
    rw [SSet.yonedaEquiv_symm_naturality_left, ← hy, Equiv.symm_apply_apply]
  obtain ⟨m, hm, g, τ', hg⟩ := hτ
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective g
  have hkn : k < n := by
    refine (SimplexCategory.len_le_of_epi s).lt_of_ne fun e => ?_
    obtain rfl : k = n := e
    have hdeg : SSet.yonedaEquiv τ ∈ C.degenerate k :=
      ⟨m, hm, θ, Set.mem_range.2 ⟨SSet.yonedaEquiv τ',
        (SSet.yonedaEquiv_naturality θ τ').trans (congrArg SSet.yonedaEquiv hg)⟩⟩
    rw [hy, SimplexCategory.eq_id_of_epi s] at hdeg
    exact y.2 ((Functor.map_id_apply C _ y.1) ▸ hdeg)
  refine ⟨k, hkn, s, _, SimplexCategory.epi_iff_surjective.1 hs, hτs, fun l θ σ hθ x x' hx => ?_⟩
  let e := Limits.factorThruImage θ
  let i := Limits.image.ι θ
  obtain ⟨k', h, hh, y', hy'⟩ :=
    C.exists_nonDegenerate (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ σ))
  have hτi : SSet.stdSimplex.map e ≫ SSet.stdSimplex.map i ≫ σ = τ := by
    rw [← Category.assoc, map_comp_map, Limits.image.fac θ, hθ]
  have hy₂ : SSet.yonedaEquiv τ = C.map (e ≫ h).op y'.1 := by
    rw [op_comp, Functor.map_comp_apply, ← hy', ← hτi]
    exact (SSet.yonedaEquiv_naturality e _).symm
  have : Epi (e ≫ h) := epi_comp _ _
  obtain rfl := C.unique_nonDegenerate_dim _ s y hy (e ≫ h) y' hy₂
  have hsh : s = e ≫ h := C.unique_nonDegenerate_map _ s y hy (e ≫ h) y' hy₂
  have hi : Function.Injective i.toOrderHom :=
    SimplexCategory.mono_iff_injective.1 inferInstance
  have he : e.toOrderHom x = e.toOrderHom x' := hi (by
    change (e ≫ i).toOrderHom x = (e ≫ i).toOrderHom x'
    rwa [Limits.image.fac θ])
  rw [hsh]
  exact congrArg h.toOrderHom he

/-- The retraction onto first points passes to every presentation of a simplex as a
degeneracy. -/
theorem exists_shrink_factor (τ : (Δ[n] : SSet.{u}) ⟶ C) {k : ℕ} (s : ⦋n⦌ ⟶ ⦋k⦌)
    (first : Fin (k + 1) → Fin (n + 1))
    (hle : ∀ x, first (s.toOrderHom x) ≤ x) (hmono : Monotone first)
    (hfac : ∀ (l : ℕ) (θ : ⦋n⦌ ⟶ ⦋l⦌) (σ : (Δ[l] : SSet.{u}) ⟶ C),
      SSet.stdSimplex.map θ ≫ σ = τ →
        ∀ x y, θ.toOrderHom x = θ.toOrderHom y → s.toOrderHom x = s.toOrderHom y)
    (hdτ : shrink.{u} ⟨fun x => first (s.toOrderHom x), hmono.comp s.toOrderHom.monotone⟩ hle ≫ τ =
      fst _ _ ≫ τ) (l : ℕ) (hl : l < n) (g : (Δ[n] : SSet.{u}) ⟶ Δ[l])
    (σ : (Δ[l] : SSet.{u}) ⟶ C) (hg : g ≫ σ = τ) :
    ∃ l', l' < n ∧ ∃ (e : (Δ[n] : SSet.{u}) ⟶ Δ[l']) (i : (Δ[l'] : SSet.{u}) ⟶ Δ[l])
      (ψ : (Δ[l'] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[l']), e ≫ i = g ∧
        e ▷ Δ[1] ≫ ψ =
          shrink ⟨fun x => first (s.toOrderHom x), hmono.comp s.toOrderHom.monotone⟩ hle ≫ e ∧
        ψ ≫ i ≫ σ = fst _ _ ≫ i ≫ σ := by
  let d : Fin (n + 1) →o Fin (n + 1) :=
    ⟨fun x => first (s.toOrderHom x), hmono.comp s.toOrderHom.monotone⟩
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective g
  obtain ⟨l', e, he, i, hi, hei⟩ : ∃ (l' : ℕ) (e : ⦋n⦌ ⟶ ⦋l'⦌) (_ : Epi e) (i : ⦋l'⦌ ⟶ ⦋l⦌)
      (_ : Mono i), e ≫ i = θ :=
    ⟨(Limits.image θ).len, Limits.factorThruImage θ, inferInstance, Limits.image.ι θ,
      inferInstance, Limits.image.fac θ⟩
  have hesurj := SimplexCategory.epi_iff_surjective.1 he
  choose pick hpick using hesurj
  let f : Fin (l' + 1) →o Fin (l' + 1) :=
    ⟨fun z => e.toOrderHom (first (s.toOrderHom (pick z))), fun z z' h => by
      refine e.toOrderHom.monotone (hmono (s.toOrderHom.monotone ?_))
      by_contra! hc
      have := e.toOrderHom.monotone hc.le
      rw [hpick, hpick] at this
      exact hc.ne (congrArg pick (le_antisymm this h))⟩
  have hf : ∀ z, f z ≤ z := fun z =>
    (e.toOrderHom.monotone (hle (pick z))).trans (hpick z).le
  have hfe : ∀ x, f (e.toOrderHom x) = e.toOrderHom (d x) := fun x =>
    congrArg (fun w => e.toOrderHom (first w)) (hfac l θ σ hg _ _ (by
      rw [← hei]
      exact congrArg i.toOrderHom (hpick _)))
  have hψ : SSet.stdSimplex.map e ▷ Δ[1] ≫ shrink f hf =
      shrink d hle ≫ SSet.stdSimplex.map e := by
    refine SSet.hom_ext fun ⟨⟨j⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    refine (shrink_apply f hf _ i).trans
      (Eq.trans ?_ (congrArg e.toOrderHom (shrink_apply d hle z i)).symm)
    change (if z.2 i = 0 then f (e.toOrderHom (z.1 i)) else e.toOrderHom (z.1 i)) = _
    split_ifs
    · exact hfe _
    · rfl
  refine ⟨l', (SimplexCategory.len_le_of_mono i).trans_lt hl, SSet.stdSimplex.map e,
    SSet.stdSimplex.map i, shrink f hf, (map_comp_map e i).trans (congrArg _ hei), hψ, ?_⟩
  obtain ⟨⟨β, hβ⟩⟩ := isSplitEpi_of_epi e
  have hβe : SSet.stdSimplex.{u}.map β ≫ SSet.stdSimplex.map e = 𝟙 _ :=
    (map_comp_map β e).trans ((congrArg _ hβ).trans (SSet.stdSimplex.map_id _))
  have : Epi (SSet.stdSimplex.{u}.map e ▷ Δ[1]) :=
    SplitEpi.epi ⟨SSet.stdSimplex.map β ▷ Δ[1], by rw [← comp_whiskerRight, hβe, id_whiskerRight]⟩
  have hτi : SSet.stdSimplex.map e ≫ SSet.stdSimplex.map i ≫ σ = τ := by
    rw [← Category.assoc, map_comp_map, hei, hg]
  rw [← cancel_epi (SSet.stdSimplex.map e ▷ Δ[1]), reassoc_of% hψ, whiskerRight_fst_assoc,
    hτi, hdτ]

/-- A degenerate simplex retracts onto the first points of the classes of its core, compatibly
with every presentation of it as a degeneracy. -/
theorem exists_shrink (τ : (Δ[n] : SSet.{u}) ⟶ C)
    (hτ : ∃ m, m < n ∧ ∃ (g : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (τ' : (Δ[m] : SSet.{u}) ⟶ C),
      g ≫ τ' = τ) :
    ∃ φ : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n], ι₁ ≫ φ = 𝟙 _ ∧ φ ≫ τ = fst _ _ ≫ τ ∧
      (∃ m, m < n ∧ ∃ (g : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (τ' : (Δ[m] : SSet.{u}) ⟶ C)
        (r : (Δ[m] : SSet.{u}) ⟶ Δ[n]), g ≫ τ' = τ ∧ r ≫ τ = τ' ∧ ι₀ ≫ φ = g ≫ r) ∧
      ∀ l, l < n → ∀ (g : (Δ[n] : SSet.{u}) ⟶ Δ[l]) (σ : (Δ[l] : SSet.{u}) ⟶ C), g ≫ σ = τ →
        ∃ l', l' < n ∧ ∃ (e : (Δ[n] : SSet.{u}) ⟶ Δ[l']) (i : (Δ[l'] : SSet.{u}) ⟶ Δ[l])
          (ψ : (Δ[l'] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[l']),
          e ≫ i = g ∧ e ▷ Δ[1] ≫ ψ = φ ≫ e ∧ ψ ≫ i ≫ σ = fst _ _ ≫ i ≫ σ := by
  classical
  obtain ⟨k, hkn, s, σ₀, hs, hτs, hfac⟩ := exists_core τ hτ
  have hne : ∀ z, (Finset.univ.filter fun x => s.toOrderHom x = z).Nonempty := fun z =>
    (hs z).imp fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  let first : Fin (k + 1) → Fin (n + 1) := fun z =>
    (Finset.univ.filter fun x => s.toOrderHom x = z).min' (hne z)
  have hfirst : ∀ z, s.toOrderHom (first z) = z := fun z =>
    (Finset.mem_filter.1 (Finset.min'_mem _ (hne z))).2
  have hle : ∀ x, first (s.toOrderHom x) ≤ x := fun x =>
    Finset.min'_le (Finset.univ.filter fun y => s.toOrderHom y = s.toOrderHom x) x
      (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩)
  have hmono : Monotone first := fun z z' h => by
    by_contra! hc
    have := s.toOrderHom.monotone hc.le
    rw [hfirst, hfirst] at this
    exact hc.ne (congrArg first (le_antisymm this h))
  let d : Fin (n + 1) →o Fin (n + 1) :=
    ⟨fun x => first (s.toOrderHom x), hmono.comp s.toOrderHom.monotone⟩
  let sec : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨first, hmono⟩
  have hsec : SSet.stdSimplex.map sec ≫ τ = σ₀ := by
    rw [← hτs, ← Category.assoc, map_comp_map,
      show sec ≫ s = 𝟙 _ from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hfirst))]
    exact (congrArg (· ≫ _) (SSet.stdSimplex.map_id _)).trans (Category.id_comp _)
  have hds : shrink.{u} d hle ≫ SSet.stdSimplex.map s = fst _ _ ≫ SSet.stdSimplex.map s := by
    refine SSet.hom_ext fun ⟨⟨j⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    refine (congrArg s.toOrderHom (shrink_apply d hle z i)).trans ?_
    split_ifs
    · exact hfirst _
    · rfl
  have hdτ : shrink d hle ≫ τ = fst _ _ ≫ τ := by rw [← hτs, reassoc_of% hds]
  refine ⟨shrink d hle, ?_, hdτ, ⟨k, hkn, SSet.stdSimplex.map s, σ₀, SSet.stdSimplex.map sec, hτs,
    hsec, ?_⟩, fun l hl g σ hg => ?_⟩
  · refine SSet.hom_ext fun ⟨⟨j⟩⟩ => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact SSet.stdSimplex.ext _ _ fun i =>
      (shrink_apply d hle _ i).trans (if_neg (show (1 : Fin 2) ≠ 0 by decide))
  · refine SSet.hom_ext fun ⟨⟨j⟩⟩ => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact SSet.stdSimplex.ext _ _ fun i => (shrink_apply d hle _ i).trans (if_pos rfl)
  exact exists_shrink_factor τ s first hle hmono hfac hdτ l hl g σ hg

/-- The cells over a degenerate simplex retract onto lower cells, over their targets. -/
theorem exists_retraction_degenerate (τ : (Δ[n] : SSet.{u}) ⟶ C)
    (hτ : ∃ m, m < n ∧ ∃ (g : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (τ' : (Δ[m] : SSet.{u}) ⟶ C),
      g ≫ τ' = τ) :
    ∃ H : cells F τ ⊗ Δ[1] ⟶ cells F τ, ι₁ ≫ H = 𝟙 _ ∧
      H ≫ altSlice.forget _ = fst _ _ ≫ altSlice.forget _ ∧
      (∀ k c, (ι₀ ≫ H).app k c ∈ (lowerCells F τ).obj k) ∧
      ∀ k (c : (cells F τ).obj k) t, c ∈ (lowerCells F τ).obj k →
        H.app k (c, t) ∈ (lowerCells F τ).obj k := by
  obtain ⟨φ, hφ₁, hφτ, ⟨m, hm, g, τ', r, hg, hr, hφ₀⟩, hφg⟩ := exists_shrink τ hτ
  refine ⟨moveCells φ hφτ, ?_, moveCells_forget φ hφτ, fun k c => ?_, fun k c t hc => ?_⟩
  · refine (end_moveCells φ hφτ 1 (𝟙 _) hφ₁ (Category.id_comp _)).trans ?_
    exact altSlice.restrictTo_id _
  · refine ⟨m, hm, g, τ', hg, (cellsMap F r hr).app k c, ?_⟩
    refine (cellsMap_cellsMap r g hφ₀.symm hr hg (by rw [hφ₀, Category.assoc, hr, hg]) c).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (end_moveCells φ hφτ 0 _ rfl
      (by rw [← ι₀, hφ₀, Category.assoc, hr, hg])) k) c).symm
  · obtain ⟨l, hl, g, σ, hg, c', rfl⟩ := hc
    obtain ⟨l', hl', e, i, ψ, hei, hψe, hψ⟩ := hφg l hl g σ hg
    have hgσ : e ≫ i ≫ σ = τ := by rw [← Category.assoc, hei, hg]
    let z : (cells F (i ≫ σ)).obj k := (cellsMap F i rfl).app k c'
    let w : (cells F (i ≫ σ) ⊗ Δ[1]).obj k := (z, t)
    refine ⟨l', hl', e, i ≫ σ, hgσ, (moveCells ψ hψ).app k w, ?_⟩
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (moveCells_cellsMap (F := F) φ hφτ e hgσ ψ hψ hψe) k) w
    refine h₁.symm.trans (congrArg (fun x => (moveCells (F := F) φ hφτ).app k (x, t)) ?_)
    exact cellsMap_cellsMap i e hei rfl hgσ hg c'

/-! ### Squares with constant starts -/

variable (F) in
/-- The squares under the value of an object, as squares with constant starts. -/
def constantSquares (σ : (Δ[0] : SSet.{u}) ⟶ C) : squares (σ ≫ F) ⟶ squares F where
  app _ := ↾fun s => ⟨s.start ≫ σ, s.cylinder, s.target,
    by rw [s.ι₀_cylinder, Category.assoc], s.ι₁_cylinder⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    Square.ext (Category.assoc _ _ _) rfl rfl

variable (F) in
/-- The squares with constant starts and those in cells of dimension below `n`. -/
def lowSquares (n : ℕ) : (squares F).Subcomplex where
  obj k := {s | s ∈ (skeleton F n).obj k ∨ ∃ σ t, (constantSquares F σ).app k t = s}
  map θ _ hs := hs.imp (fun h => (skeleton F n).map θ h)
    fun ⟨σ, t, e⟩ => ⟨σ, _, (NatTrans.naturality_apply (constantSquares F σ) θ t).trans
      (congrArg _ e)⟩

/-- A square in a cell with constant start is in the boundary or over a constant simplex. -/
theorem mem_boundary_of_constantSquares {k : ℕ} {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {f : (Δ[k] : SSet.{u}) ⟶ Δ[n]} {c : (cells F τ) _⦋k⦌} {σ : (Δ[0] : SSet.{u}) ⟶ C}
    {t : (squares (σ ≫ F)) _⦋k⦌} (h : (constantSquares F σ).app _ t = cellSquare τ f c) :
    SSet.yonedaEquiv f ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ ∨
      ∃ g : (Δ[n] : SSet.{u}) ⟶ Δ[0], g ≫ σ = τ := by
  refine or_iff_not_imp_left.2 fun hf => ?_
  obtain ⟨⟨β, hβ⟩, -⟩ := exists_section f hf
  refine ⟨β ≫ t.start, ?_⟩
  rw [Category.assoc, show t.start ≫ σ = f ≫ τ from congrArg Square.start h, reassoc_of% hβ]

theorem lowSquares_mono {n' : ℕ} (h : n ≤ n') : lowSquares F n ≤ lowSquares F n' :=
  fun k _ hs => hs.imp_left fun h' => skeleton_mono h k h'

/-- The cells that meet the low squares. -/
theorem cellSquare_mem_lowSquares_iff {k : ℕ} (τ : (Δ[n] : SSet.{u}) ⟶ C)
    (f : (Δ[k] : SSet.{u}) ⟶ Δ[n]) (c : (cells F τ) _⦋k⦌) :
    cellSquare τ f c ∈ (lowSquares F n).obj _ ↔
      (SSet.yonedaEquiv f ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ ∨
        c ∈ (lowerCells F τ).obj _) ∨
        ∃ (g : (Δ[n] : SSet.{u}) ⟶ Δ[0]) (σ : (Δ[0] : SSet.{u}) ⟶ C), g ≫ σ = τ := by
  constructor
  · rintro (h | ⟨σ, t, h⟩)
    · exact Or.inl ((cellSquare_mem_skeleton_iff τ f c).1 h)
    · rcases mem_boundary_of_constantSquares h with h | ⟨g, hg⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨g, σ, hg⟩
  · rintro (h | ⟨g, σ, hg⟩)
    · exact Or.inl ((cellSquare_mem_skeleton_iff τ f c).2 h)
    · refine Or.inr ⟨σ, ⟨f ≫ g, (cellSquare τ f c).cylinder, c.1.2, ?_,
        (cellSquare τ f c).ι₁_cylinder⟩, Square.ext ?_ rfl rfl⟩
      · rw [(cellSquare τ f c).ι₀_cylinder]
        refine congrArg (fst _ _ ≫ ·) ?_
        refine (congrArg (fun z => (f ≫ z) ≫ F) hg.symm).trans ?_
        simp only [Category.assoc]
      · exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) hg)

/-! ### Cell by cell -/

/-- The squares over a simplicial subset of parameters, those with constant starts and those in
cells of dimension below `n`. -/
abbrev stage (P' : P.Subcomplex) (F : C ⟶ D) (n : ℕ) : (P ⊗ squares F).Subcomplex :=
  P'.unionProd (lowSquares F n)

/-- The inclusion of a vertex of a simplex. -/
abbrev vertexMap (i : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

variable (F) in
/-- The arrows of a cell over an object. -/
def cellArrows (σ : (Δ[0] : SSet.{u}) ⟶ C) : cells F σ ⟶ arrowsFrom F :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ cell σ ≫ diag F

variable (F) in
/-- An arrow out of the value at an object, as a cell over it. -/
def toCell (σ : (Δ[0] : SSet.{u}) ⟶ C) : arrowsFrom (σ ≫ F) ⟶ cells F σ :=
  let z := 𝟙 (arrowsFrom (σ ≫ F))
  altSlice.lift (snd (Δ[0] : SSet.{u}) (arrowsFrom (σ ≫ F)) ▷ Δ[1] ≫ arrowsFrom.homotopy z)
    (arrowsFrom.π _)
    (by
      rw [ι₀_comp_assoc, arrowsFrom.ι₀_homotopy]
      simp only [← Category.assoc]
      congr 2
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by rw [ι₁_comp_assoc, arrowsFrom.ι₁_homotopy, Category.id_comp])

variable (F) in
/-- A cell over an object, as a square under its value. -/
def toSquare (σ : (Δ[0] : SSet.{u}) ⟶ C) : cells F σ ⟶ squares (σ ≫ F) :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ cell (F := σ ≫ F) (𝟙 _)

theorem toSquare_constantSquares (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    toSquare F σ ≫ constantSquares F σ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ cell σ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Square.ext (congrArg (· ≫ σ) (Category.comp_id _)) rfl rfl

theorem toCell_diag (σ : (Δ[0] : SSet.{u}) ⟶ C) {d : SimplexCategoryᵒᵖ}
    (t : (squares (σ ≫ F)).obj d) :
    ((toCell F σ).app d ((diag (σ ≫ F)).app d t)).1 =
      ((snd _ _ ▷ Δ[1]) ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ t.cylinder, t.target) := by
  have h : (toCell F σ).app d ((diag (σ ≫ F)).app d t) =
      (toCell F σ).app d (SSet.yonedaEquiv t.arrow) := rfl
  rw [h]
  refine Prod.ext ?_ ?_
  · change ((_ ◁ SSet.yonedaEquiv.symm (SSet.yonedaEquiv t.arrow)) ▷ Δ[1]) ≫ _ ≫ _ = _
    rw [Equiv.symm_apply_apply, ← comp_whiskerRight_assoc, whiskerLeft_snd,
      comp_whiskerRight_assoc, ← arrowsFrom.homotopy_comp, Category.comp_id]
    exact congrArg (_ ≫ ·) (arrowsFrom.homotopy_mk _ _ _)
  · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv t.arrow) ≫ _ = _
    rw [Equiv.symm_apply_apply]
    exact t.arrow_π

theorem toSquare_diag_toCell (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    toSquare F σ ≫ diag (σ ≫ F) ≫ toCell F σ = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
  refine (toCell_diag σ ((toSquare F σ).app d c)).trans (Prod.ext ?_ rfl)
  refine Eq.trans ?_ (Category.id_comp c.1.1)
  ext e ⟨⟨a, b⟩, t⟩
  obtain ⟨⟨k⟩⟩ := e
  exact congrArg (fun z => c.1.1.app _ ((z, b), t))
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

theorem constantSquares_diag (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    constantSquares F σ ≫ diag F = diag (σ ≫ F) ≫ toCell F σ ≫ cellArrows F σ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => congrArg SSet.yonedaEquiv ?_
  refine arrowsFrom.hom_ext ?_ ?_
  · refine (arrowsFrom.mk_base _ _ _).trans (Eq.trans ?_ (arrowsFrom.mk_base _ _ _).symm)
    exact congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine (arrowsFrom.homotopy_mk _ _ _).trans (Eq.trans ?_ (arrowsFrom.homotopy_mk _ _ _).symm)
    change _ = _ ≫ (_ ▷ _) ▷ Δ[1] ≫ ((toCell F σ).app d ((diag (σ ≫ F)).app d t)).1.1
    rw [toCell_diag]
    ext e ⟨b, t⟩
    rfl

variable (F) in
/-- The boundary cells with the parameters on the given part. -/
abbrev cellBoundary (P' : P.Subcomplex) (n : ℕ) (σ : (Δ[0] : SSet.{u}) ⟶ C) :
    (P ⊗ ((Δ[n] : SSet.{u}) ⊗ cells F σ)).Subcomplex :=
  P'.unionProd ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (fst _ _))

theorem vertex_mem_boundary (i : Fin (n + 2)) {d : SimplexCategoryᵒᵖ}
    (x : (Δ[0] : SSet.{u}).obj d) :
    (vertexMap i).app d x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
  obtain ⟨⟨k⟩⟩ := d
  rw [mem_boundary_iff_notMem_range]
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, fun ⟨l, hl⟩ => hj hl.symm⟩

/-- A vertex of the boundary cells. -/
def vertexPart (P' : P.Subcomplex) (σ : (Δ[0] : SSet.{u}) ⟶ C) (i : Fin (n + 2)) :
    P ⊗ cells F σ ⟶ (cellBoundary F P' (n + 1) σ : SSet.{u}) :=
  Subcomplex.lift (P ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)) (by
    rintro d _ ⟨⟨x, c⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      (vertex_mem_boundary i ((SSet.stdSimplex.isTerminalObj₀.from _).app d c))))

variable (u : P ⊗ D ⟶ S) (q : X ⟶ S) (P' : P.Subcomplex)
  (G₀ : (P' : SSet.{u}) ⊗ arrowsFrom F ⟶ X) (G : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, P ⊗ cells F σ ⟶ X)

/-- Families on the stages: over the targets, the given ones on the given parameters and, on the
squares with constant starts, those of their diagonals. -/
def IsStageFamily (Φ : (stage P' F n : SSet.{u}) ⟶ X) : Prop :=
  Φ ≫ q = (stage P' F n).ι ≫ P ◁ target F ≫ u ∧
    (∀ d (x : (stage P' F n : SSet.{u}).obj d) (h : x.1.1 ∈ P'.obj d),
      Φ.app d x = G₀.app d (⟨x.1.1, h⟩, (diag F).app d x.1.2)) ∧
    ∀ (σ : (Δ[0] : SSet.{u}) ⟶ C) d (x : (P ⊗ squares (σ ≫ F)).obj d) h,
      Φ.app d ⟨(x.1, (constantSquares F σ).app d x.2), h⟩ =
        (G σ).app d (x.1, (toCell F σ).app d ((diag (σ ≫ F)).app d x.2))

variable {u q P' G₀ G}

theorem exists_stage_one (hG₀ : G₀ ≫ q = (P'.ι ⊗ₘ arrowsFrom.π F) ≫ u)
    (hG : ∀ σ, G σ ≫ q = P ◁ altSlice.forget _ ≫ u)
    (hG' : ∀ σ, P'.ι ▷ _ ≫ G σ = (P' : SSet.{u}) ◁ cellArrows F σ ≫ G₀) :
    ∃ Φ : (stage P' F 1 : SSet.{u}) ⟶ X, IsStageFamily u q P' G₀ G Φ := by
  let A : (P ⊗ squares F).Subcomplex := P'.preimage (fst _ _)
  let w : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, P ⊗ squares (σ ≫ F) ⟶ P ⊗ squares F := fun σ =>
    P ◁ constantSquares F σ
  let g : ∀ σ : (Δ[0] : SSet.{u}) ⟶ C, P ⊗ squares (σ ≫ F) ⟶ X := fun σ =>
    P ◁ (diag (σ ≫ F) ≫ toCell F σ) ≫ G σ
  let toP : (A : SSet.{u}) ⟶ (P' : SSet.{u}) := Subcomplex.lift (A.ι ≫ fst _ _) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)
  obtain ⟨Φ, hA, hg⟩ := exists_desc_family A (stage P' F 1)
    (fun d x hx => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)) w
    (lift toP (A.ι ≫ snd _ _ ≫ diag F) ≫ G₀) g
    (fun σ d x => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inr ⟨σ, x.2, rfl⟩)))
    (fun d x hx hxA => by
      obtain ⟨p, s⟩ := x
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with
        (⟨m, hm, τ, f, c, rfl⟩ | ⟨σ, t, rfl⟩) | h
      · obtain rfl : m = 0 := by omega
        refine ⟨τ, (p, (toSquare F τ).app d c), Prod.ext rfl ?_⟩
        refine (ConcreteCategory.congr_hom
          (NatTrans.congr_app (toSquare_constantSquares τ) d) c :).trans ?_
        exact congrArg (cellSquare τ · c) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · exact ⟨σ, (p, t), rfl⟩
      · exact absurd h hxA)
    (fun σ d x h => by
      let y : ((P' : SSet.{u}) ⊗ cells F σ).obj d :=
        (⟨x.1, h⟩, (toCell F σ).app d ((diag (σ ≫ F)).app d x.2))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hG' σ) d) y :).trans ?_
      exact congrArg (fun z => G₀.app d (⟨x.1, h⟩, z))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (constantSquares_diag σ) d) x.2 :).symm)
    (fun σ τ d x y hxy _ => by
      obtain ⟨p, t⟩ := x
      obtain ⟨p', t'⟩ := y
      obtain rfl : p = p' := congrArg Prod.fst hxy
      have hs : (constantSquares F σ).app d t = (constantSquares F τ).app d t' :=
        congrArg Prod.snd hxy
      obtain ⟨⟨k⟩⟩ := d
      obtain rfl : σ = τ := by
        refine (Category.id_comp σ).symm.trans (Eq.trans ?_ (Category.id_comp τ))
        rw [show 𝟙 (Δ[0] : SSet.{u}) = vertexMap (n := k) 0 ≫ t.start from
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.assoc,
          show t.start ≫ σ = t'.start ≫ τ from congrArg Square.start hs,
          show t'.start = t.start from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.assoc]
      obtain rfl : t = t' := Square.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (congrArg Square.cylinder hs :) (congrArg Square.target hs :)
      rfl)
  refine ⟨Φ, ?_, fun d x h => (ConcreteCategory.congr_hom (NatTrans.congr_app hA d)
    ⟨x.1, h⟩ :), fun σ d x h => hg σ d x⟩
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, s⟩, hx⟩ => ?_
  change q.app d (Φ.app d _) = u.app d (p, (target F).app d s)
  have h₃ : (arrowsFrom.π F).app d ((diag F).app d s) = (target F).app d s :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (diag_π (F := F)) d) s :)
  by_cases hp : p ∈ P'.obj d
  · let y : ((P' : SSet.{u}) ⊗ arrowsFrom F).obj d := (⟨p, hp⟩, (diag F).app d s)
    have h₁ : Φ.app d ⟨(p, s), hx⟩ = G₀.app d y :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA d)
        (⟨(p, s), hp⟩ : (A : SSet.{u}).obj d) :)
    have h₂ : q.app d (G₀.app d y) = u.app d (p, (arrowsFrom.π F).app d ((diag F).app d s)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ d) y :)
    rw [h₁, h₂, h₃]
  · obtain ⟨σ, t, rfl⟩ : ∃ σ t, (constantSquares F σ).app d t = s := by
      obtain ⟨m, hm, τ, f, c, rfl⟩ | h :=
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right hp
      · obtain rfl : m = 0 := by omega
        refine ⟨τ, (toSquare F τ).app d c, (ConcreteCategory.congr_hom
          (NatTrans.congr_app (toSquare_constantSquares τ) d) c :).trans ?_⟩
        exact congrArg (cellSquare τ · c) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · exact h
    let y : (P ⊗ squares (σ ≫ F)).obj d := (p, t)
    refine (congrArg (q.app d) (hg σ d y)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hG σ) d)
      ((p, (toCell F σ).app d ((diag (σ ≫ F)).app d t)) : (P ⊗ cells F σ).obj d) :).trans ?_
    refine congrArg (fun z => u.app d (p, z)) ?_
    change SSet.yonedaEquiv ((toCell F σ).app d ((diag (σ ≫ F)).app d t)).1.2 = _
    rw [toCell_diag]
    rfl

/-- A family extends to a cell along a homotopy over the targets that keeps the lower cells, from
its start. -/
theorem exists_cell_extension [Quasicategory D] [Quasicategory S] [InnerFibration q]
    {Φ : (stage P' F (n + 1) : SSet.{u}) ⟶ X}
    (hΦ : Φ ≫ q = (stage P' F (n + 1)).ι ≫ P ◁ target F ≫ u)
    (τ : (Δ[n + 1] : SSet.{u}) ⟶ C) (H : cells F τ ⊗ Δ[1] ⟶ cells F τ) (hH₁ : ι₁ ≫ H = 𝟙 _)
    (hH : H ≫ altSlice.forget _ = fst _ _ ≫ altSlice.forget _)
    (hlow : ∀ d (c : (cells F τ).obj d) t, c ∈ (lowerCells F τ).obj d →
      H.app d (c, t) ∈ (lowerCells F τ).obj d)
    (a : P ⊗ ((Δ[n + 1] : SSet.{u}) ⊗ cells F τ) ⟶ X)
    (ha : a ≫ q = P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u)
    (haΦ : ∀ d (x : (P ⊗ ((Δ[n + 1] : SSet.{u}) ⊗ cells F τ)).obj d),
      (P ◁ cell τ).app d x ∈ (stage P' F (n + 1)).obj d → ∀ hx,
      a.app d x = Φ.app d
        ⟨(P ◁ cell τ).app d (x.1, x.2.1, (ι₀ ≫ H).app d x.2.2), hx⟩) :
    ∃ g : P ⊗ ((Δ[n + 1] : SSet.{u}) ⊗ cells F τ) ⟶ X,
      g ≫ q = P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u ∧
      ∀ d x (hx : (P ◁ cell τ).app d x ∈ (stage P' F (n + 1)).obj d),
        g.app d x = Φ.app d ⟨_, hx⟩ := by
  let B := P ⊗ ((Δ[n + 1] : SSet.{u}) ⊗ cells F τ)
  let A : B.Subcomplex := (stage P' F (n + 1)).preimage (P ◁ cell τ)
  let HB : B ⊗ Δ[1] ⟶ B := lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ H))
  have hmem : ∀ {k} (x : B _⦋k⦌), x ∈ A.obj _ ↔ x.2.1 ∈ (∂Δ[n + 1] :
      (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ ∨ x.2.2 ∈ (lowerCells F τ).obj _ ∨
        (∃ (g : (Δ[n + 1] : SSet.{u}) ⟶ Δ[0]) (σ : (Δ[0] : SSet.{u}) ⟶ C), g ≫ σ = τ) ∨
        x.1 ∈ P'.obj _ := fun {k} x => by
    refine (Subcomplex.mem_unionProd_iff _ _ _).trans ?_
    refine (or_congr (cellSquare_mem_lowSquares_iff τ _ x.2.2) Iff.rfl).trans ?_
    rw [Equiv.apply_symm_apply, or_assoc, or_assoc]
    exact Iff.rfl
  have hkeep : ∀ d (x : B.obj d) (t : (Δ[1] : SSet.{u}).obj d), x ∈ A.obj d →
      HB.app d (x, t) ∈ A.obj d := fun d x t hx => by
    obtain ⟨⟨k⟩⟩ := d
    rcases (hmem x).1 hx with h | h | h
    · exact (hmem _).2 (Or.inl h)
    · exact (hmem _).2 (Or.inr (Or.inl (hlow _ _ _ h)))
    · exact (hmem _).2 (Or.inr (Or.inr h))
  let HA : (A : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u}) := Subcomplex.lift (A.ι ▷ Δ[1] ≫ HB) (by
    rintro d _ ⟨⟨x, t⟩, rfl⟩
    exact hkeep d x.1 t x.2)
  let toStage : (A : SSet.{u}) ⟶ (stage P' F (n + 1) : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ P ◁ cell τ) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj _ := fun ⟨p, x, c⟩ => (hmem _).2 (Or.inl (by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact vertex_mem_boundary i (stdSimplex.obj₀Equiv.symm 0)))
  have hb : P ◁ cell τ ≫ P ◁ target F ≫ u = P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, cell_target]
  obtain ⟨g, hg, hgq⟩ := exists_extension_of_retraction A hA
    (P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u) HB
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, x, c⟩ => ?_
      exact congrArg (fun z => (p, x, z))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) c :))
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, x, c⟩, t⟩ => ?_
      exact congrArg (fun z => u.app d (p, z))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
          ((c, t) : (cells F τ ⊗ Δ[1]).obj d) :))
    HA rfl (toStage ≫ Φ)
    (by rw [Category.assoc, hΦ, ← hb]; rfl)
    a ha
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => haΦ d x.1 x.2 _)
    (fun x => by
      obtain ⟨⟨p, b, c⟩, hx⟩ := x
      let κ : cells F τ ⟶ (A : SSet.{u}) := Subcomplex.lift
        (lift (SSet.const p) (lift (SSet.const b) (𝟙 _))) (by
          rintro d _ ⟨y, rfl⟩
          obtain ⟨⟨k⟩⟩ := d
          obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
          exact (hmem _).2 (Or.inl
            (vertex_mem_boundary i ((SSet.stdSimplex.isTerminalObj₀.from _).app _ y))))
      let e : (Δ[1] : SSet.{u}) ⟶ cells F τ := lift (SSet.const c) (𝟙 _) ≫ H
      have he : (cells F τ).IsInvertibleEdge (SSet.yonedaEquiv e) := by
        refine (altSlice.leftFibrations_forget (τ ≫ F)).isInvertibleEdge_of_map ?_
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_fst_assoc, const_comp]
        exact ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun φ => D.map (Quiver.Hom.op φ) _)
          (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))⟩
      refine (congrArg X.IsInvertibleEdge (SSet.yonedaEquiv_comp e (κ ≫ toStage ≫ Φ))).mpr
        (isInvertibleEdge_app _ he))
  refine ⟨g, hgq, fun d x hx => ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hg d) (⟨x, hx⟩ : (A : SSet.{u}).obj d)

/-- Restriction of the cells to the cells over a vertex is over the targets. -/
theorem cellsMap_forget {l : ℕ} (g : (Δ[l] : SSet.{u}) ⟶ Δ[n]) {τ : (Δ[n] : SSet.{u}) ⟶ C}
    {τ' : (Δ[l] : SSet.{u}) ⟶ C} (h : g ≫ τ = τ') :
    cellsMap F g h ≫ altSlice.forget _ = altSlice.forget _ :=
  altSlice.restrictTo_forget g _

/-- Restriction of the cells to the last vertex is a trivial fibration. -/
theorem trivialFibrations_cellsMap_last [Quasicategory D] (τ : (Δ[n] : SSet.{u}) ⟶ C) :
    trivialFibrations (cellsMap F (vertexMap (Fin.last n)) (τ := τ) rfl) := by
  have : Mono (vertexMap.{u} (Fin.last n)) :=
    SplitMono.mono ⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact trivialFibrations_comp
    (altSlice.trivialFibrations_restrict_of_isOrth _ _ fun z =>
      sliceOver.isOrth_lastVertex (LiftsHomotopiesFromOne.altSliceOver_forget z) n _)
    (trivialFibrations_of_isIso (eqToHom _))

variable (u q P' G₀ G)

/-- Boundaries of families on the arrows out of an object fill when they come from the given
families at arrows over the targets and end at the given one. -/
def HasFills : Prop :=
  ∀ (m : ℕ) (σ : (Δ[0] : SSet.{u}) ⟶ C) (f : (cellBoundary F P' (m + 1) σ : SSet.{u}) ⟶ X),
    f ≫ q = (cellBoundary F P' (m + 1) σ).ι ≫ P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u →
    (∃ a : (Δ[m + 1] : SSet.{u}) ⊗ cells F σ ⟶ arrowsFrom F,
      a ≫ arrowsFrom.π F = snd _ _ ≫ altSlice.forget _ ∧
      ∀ d (x : (cellBoundary F P' (m + 1) σ : SSet.{u}).obj d) (h : x.1.1 ∈ P'.obj d),
        f.app d x = G₀.app d (⟨x.1.1, h⟩, a.app d x.1.2)) →
    (∀ i, ∃ (σ' : (Δ[0] : SSet.{u}) ⟶ C) (e : cells F σ ⟶ cells F σ'),
      e ≫ altSlice.forget _ = altSlice.forget _ ∧ vertexPart P' σ i ≫ f = P ◁ e ≫ G σ') →
    vertexPart P' σ (Fin.last _) ≫ f = G σ →
    ∃ g : P ⊗ ((Δ[m + 1] : SSet.{u}) ⊗ cells F σ) ⟶ X, (cellBoundary F P' (m + 1) σ).ι ≫ g = f ∧
      g ≫ q = P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u

variable {u q P' G₀ G}

/-- A family on a stage extends to a cell of the next dimension. -/
theorem exists_cell_family [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (hfill : HasFills (F := F) u q P' G₀ G) {Φ : (stage P' F (m + 1) : SSet.{u}) ⟶ X}
    (hΦ : IsStageFamily u q P' G₀ G Φ) (τ : (Δ[m + 1] : SSet.{u}) ⟶ C) :
    ∃ g : P ⊗ ((Δ[m + 1] : SSet.{u}) ⊗ cells F τ) ⟶ X,
      g ≫ q = P ◁ (snd _ _ ≫ altSlice.forget _) ≫ u ∧
      ∀ d x (hx : (P ◁ cell τ).app d x ∈ (stage P' F (m + 1)).obj d),
        g.app d x = Φ.app d ⟨_, hx⟩ := by
  by_cases hτ : ∃ l, l < m + 1 ∧ ∃ (g : (Δ[m + 1] : SSet.{u}) ⟶ Δ[l])
      (τ' : (Δ[l] : SSet.{u}) ⟶ C), g ≫ τ' = τ
  · obtain ⟨H, hH₁, hH, hH₀, hlow⟩ := exists_retraction_degenerate (F := F) τ hτ
    let toStage : P ⊗ ((Δ[m + 1] : SSet.{u}) ⊗ cells F τ) ⟶ (stage P' F (m + 1) : SSet.{u}) :=
      Subcomplex.lift (P ◁ ((Δ[m + 1] : SSet.{u}) ◁ (ι₀ ≫ H) ≫ cell τ)) (by
        rintro d _ ⟨⟨p, y, c⟩, rfl⟩
        obtain ⟨⟨k⟩⟩ := d
        exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
          ((cellSquare_mem_lowSquares_iff τ _ _).2 (Or.inl (Or.inr (hH₀ _ c))))))
    refine exists_cell_extension hΦ.1 τ H hH₁ hH (fun d c t => hlow d c t) (toStage ≫ Φ) ?_
      fun d x _ _ => rfl
    rw [Category.assoc, hΦ.1]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    let y : (cells F τ ⊗ Δ[1]).obj d := (ι₀ : cells F τ ⟶ _).app d x.2.2
    exact congrArg (fun z => u.app d (x.1, z))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hH d) y :).trans
        (congrArg ((altSlice.forget _).app d)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_fst (X := cells F τ)) d) x.2.2 :)))
  · let σ := vertexMap (Fin.last (m + 1)) ≫ τ
    let res : cells F τ ⟶ cells F σ := cellsMap F (vertexMap (Fin.last (m + 1))) rfl
    have hres : trivialFibrations res := trivialFibrations_cellsMap_last τ
    let j : cells F σ ⟶ cells F τ := trivialFibrationSection hres
    have hj : j ≫ res = 𝟙 _ := trivialFibrationSection_comp hres
    have hjf : j ≫ altSlice.forget (τ ≫ F) = altSlice.forget (σ ≫ F) := by
      rw [← cellsMap_forget (F := F) (vertexMap (Fin.last (m + 1))) (τ := τ) rfl, reassoc_of% hj]
    obtain ⟨H, hH₀, hH₁, hHres, -⟩ :=
      exists_invertibleTransformation_of_comp_eq hres (f := res ≫ j) (g := 𝟙 _)
        (by rw [Category.assoc, hj, Category.comp_id, Category.id_comp])
    have hH : H ≫ altSlice.forget (τ ≫ F) = fst _ _ ≫ altSlice.forget (τ ≫ F) := by
      rw [← cellsMap_forget (F := F) (vertexMap (Fin.last (m + 1))) (τ := τ) rfl,
        reassoc_of% hHres, reassoc_of% hj]
    have hmem : ∀ {d} (p : P.obj d) (y : (Δ[m + 1] : SSet.{u}).obj d) (c : (cells F τ).obj d),
        (p, (cell τ).app d (y, c)) ∈ (stage P' F (m + 1)).obj d ↔
          y ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d ∨ p ∈ P'.obj d := by
      rintro ⟨⟨k⟩⟩ p y c
      refine (Subcomplex.mem_unionProd_iff _ _ _).trans (or_congr ?_ Iff.rfl)
      refine (cellSquare_mem_lowSquares_iff τ _ c).trans ⟨?_, fun h => Or.inl (Or.inl ?_)⟩
      · rintro ((h | ⟨l, hl, g, τ', hg, -⟩) | ⟨g, σ, hg⟩)
        · rwa [Equiv.apply_symm_apply] at h
        · exact absurd ⟨l, hl, g, τ', hg⟩ hτ
        · exact absurd ⟨0, m.succ_pos, g, σ, hg⟩ hτ
      · rwa [Equiv.apply_symm_apply]
    let toStage : (cellBoundary F P' (m + 1) σ : SSet.{u}) ⟶ (stage P' F (m + 1) : SSet.{u}) :=
      Subcomplex.lift ((cellBoundary F P' (m + 1) σ).ι ≫
        P ◁ ((Δ[m + 1] : SSet.{u}) ◁ j ≫ cell τ)) (by
        rintro d _ ⟨x, rfl⟩
        exact (hmem _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2))
    have hv : ∀ i : Fin (m + 2), vertexPart P' σ i ≫ toStage ≫ Φ =
        P ◁ (j ≫ cellsMap F (vertexMap i) rfl) ≫ G (vertexMap i ≫ τ) := fun i => by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      let c : (cells F τ).obj d := j.app d x.2
      let y : (P ⊗ cells F (vertexMap i ≫ τ)).obj d :=
        (x.1, (cellsMap F (vertexMap i) rfl).app d c)
      let z : (P ⊗ squares ((vertexMap i ≫ τ) ≫ F)).obj d :=
        (x.1, (toSquare F (vertexMap i ≫ τ)).app d y.2)
      refine Eq.trans ?_ ((hΦ.2.2 (vertexMap i ≫ τ) d z ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (Or.inr ⟨_, z.2, rfl⟩)))).trans (congrArg (fun w => (G _).app d (x.1, w))
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (toSquare_diag_toCell (vertexMap i ≫ τ)) d) y.2 :)))
      refine congrArg (Φ.app d) (Subtype.ext (Prod.ext rfl ?_))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (toSquare_constantSquares (vertexMap i ≫ τ)) d) y.2 :).symm
      refine Eq.trans ?_ (cellSquare_comp_cellsMap (vertexMap i) rfl _ c).symm
      refine congrArg (cellSquare τ · c) ?_
      refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm
      rfl
    obtain ⟨g, hg, hgq⟩ := hfill m σ (toStage ≫ Φ)
      (by
        rw [Category.assoc, hΦ.1]
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact congrArg (fun z => u.app d (x.1.1, z))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hjf d) x.1.2.2 :))
      ⟨(Δ[m + 1] : SSet.{u}) ◁ j ≫ cell τ ≫ diag F, by
        rw [Category.assoc, Category.assoc, diag_π, cell_target, whiskerLeft_snd_assoc, hjf],
        fun d x h => hΦ.2.1 d (toStage.app d x) h⟩
      (fun i => ⟨vertexMap i ≫ τ, j ≫ cellsMap F (vertexMap i) rfl,
        by rw [Category.assoc, cellsMap_forget, hjf], hv i⟩)
      (by rw [hv]; change P ◁ (j ≫ res) ≫ G σ = G σ
          rw [hj, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    refine exists_cell_extension hΦ.1 τ H hH₁ hH
      (fun d c t ⟨l, hl, g, τ', hg, _⟩ => absurd ⟨l, hl, g, τ', hg⟩ hτ)
      (P ◁ ((Δ[m + 1] : SSet.{u}) ◁ res) ≫ g) ?_ fun d x hx _ => ?_
    · rw [Category.assoc, hgq, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd_assoc,
        cellsMap_forget]
    · have hb : (x.1, x.2.1, res.app d x.2.2) ∈ (cellBoundary F P' (m + 1) σ).obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 ((hmem x.1 x.2.1 x.2.2).1 hx)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg d) ⟨_, hb⟩ :).trans ?_
      refine congrArg (Φ.app d) (Subtype.ext ?_)
      exact congrArg (fun z => (x.1, (cell τ).app d (x.2.1, z)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) x.2.2 :).symm

/-- A family on a stage extends to the next one. -/
theorem exists_stage_succ [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (hfill : HasFills (F := F) u q P' G₀ G) {Φ : (stage P' F (m + 1) : SSet.{u}) ⟶ X}
    (hΦ : IsStageFamily u q P' G₀ G Φ) :
    ∃ Φ' : (stage P' F (m + 2) : SSet.{u}) ⟶ X, IsStageFamily u q P' G₀ G Φ' ∧
      ∀ d x (hx : x.1 ∈ (stage P' F (m + 1)).obj d), Φ'.app d x = Φ.app d ⟨x.1, hx⟩ := by
  choose g hgq hg using exists_cell_family hfill hΦ
  have hst : ∀ {d} {x : (P ⊗ squares F).obj d},
      x.2 ∈ (lowSquares F (m + 1)).obj d ∨ x.1 ∈ P'.obj d → x ∈ (stage P' F (m + 1)).obj d :=
    fun h => (Subcomplex.mem_unionProd_iff _ _ _).2 h
  have hle : stage P' F (m + 1) ≤ stage P' F (m + 2) := fun d x hx =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp_left
      fun h => lowSquares_mono (Nat.le_succ _) d h)
  obtain ⟨Φ', hA, hg'⟩ := exists_desc_family (stage P' F (m + 1)) (stage P' F (m + 2)) hle
    (fun τ : (Δ[m + 1] : SSet.{u}) ⟶ C => P ◁ cell (F := F) τ) Φ g
    (fun τ d x => (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (Or.inl (cellSquare_mem_skeleton (Nat.lt_succ_self _) τ _ x.2.2))))
    (fun d x hx hxA => by
      obtain ⟨p, s⟩ := x
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with (⟨l, hl, τ, f, c, rfl⟩ | h) | h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
        · exact absurd (hst
            (Or.inl (Or.inl (cellSquare_mem_skeleton hl' τ f c)))) hxA
        · refine ⟨τ, (p, SSet.yonedaEquiv f, c), Prod.ext rfl ?_⟩
          exact congrArg (cellSquare τ · c) (Equiv.symm_apply_apply _ _)
      · exact absurd (hst (Or.inl (Or.inr h))) hxA
      · exact absurd (hst (Or.inr h)) hxA)
    (fun τ d x h => hg τ d x h)
    (fun τ τ' d x y hxy hxA => by
      obtain ⟨⟨k⟩⟩ := d
      obtain ⟨p, a, c⟩ := x
      obtain ⟨p', a', c'⟩ := y
      obtain rfl : p = p' := congrArg Prod.fst hxy
      obtain ⟨rfl, ha, rfl⟩ := eq_of_cellSquare_eq (congrArg Prod.snd hxy :)
        fun hs => hxA (hst (Or.inl (Or.inl hs)))
      obtain rfl := SSet.yonedaEquiv.symm.injective ha
      rfl)
  have hA' : ∀ d x (hx : x.1 ∈ (stage P' F (m + 1)).obj d),
      Φ'.app d x = Φ.app d ⟨x.1, hx⟩ := fun d x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hA d) ⟨x.1, hx⟩
  refine ⟨Φ', ⟨?_, fun d x h => ?_, fun σ d x h => ?_⟩, hA'⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    by_cases hx : x.1 ∈ (stage P' F (m + 1)).obj d
    · refine (congrArg (q.app d) (hA' d x hx)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.1 d) ⟨x.1, hx⟩ :)
    · obtain ⟨⟨p, s⟩, hs⟩ := x
      obtain ⟨l, hl, τ, f, c, rfl⟩ := (((Subcomplex.mem_unionProd_iff _ _ _).1 hs).resolve_right
        fun h => hx (hst (Or.inr h))).resolve_right
        fun h => hx (hst (Or.inl (Or.inr h)))
      obtain hl' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hl
      · exact absurd (hst
          (Or.inl (Or.inl (cellSquare_mem_skeleton hl' τ f c)))) hx
      · obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
        let y : (P ⊗ ((Δ[m + 1] : SSet.{u}) ⊗ cells F τ)).obj d := (p, a, c)
        refine (congrArg (q.app d) (hg' τ d y)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hgq τ) d) y
  · exact (hA' d x ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))).trans (hΦ.2.1 d _ h)
  · exact (hA' d _ ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (Or.inr ⟨σ, x.2, rfl⟩)))).trans (hΦ.2.2 σ d x _)

/-- **A family on the squares of arrows from families on the arrows out of each object.** -/
theorem exists_family_on_squares [Quasicategory D] [Quasicategory S] [InnerFibration q]
    (hG₀ : G₀ ≫ q = (P'.ι ⊗ₘ arrowsFrom.π F) ≫ u)
    (hG : ∀ σ, G σ ≫ q = P ◁ altSlice.forget _ ≫ u)
    (hG' : ∀ σ, P'.ι ▷ _ ≫ G σ = (P' : SSet.{u}) ◁ cellArrows F σ ≫ G₀)
    (hfill : HasFills (F := F) u q P' G₀ G) :
    ∃ Φ : P ⊗ squares F ⟶ X, Φ ≫ q = P ◁ target F ≫ u ∧
      P'.ι ▷ _ ≫ Φ = (P' : SSet.{u}) ◁ diag F ≫ G₀ ∧
      ∀ σ, P ◁ constantSquares F σ ≫ Φ = P ◁ (diag (σ ≫ F) ≫ toCell F σ) ≫ G σ := by
  let Fam (k : ℕ) := {Φ : (stage P' F (k + 1) : SSet.{u}) ⟶ X // IsStageFamily u q P' G₀ G Φ}
  choose next hnext hext using fun (k : ℕ) (Φ : Fam k) => exists_stage_succ hfill Φ.2
  obtain ⟨Φ₁, hΦ₁⟩ := exists_stage_one hG₀ hG hG'
  let seq : ∀ k, Fam k := fun k =>
    Nat.rec (motive := Fam) ⟨Φ₁, hΦ₁⟩ (fun k Φ => ⟨next k Φ, hnext k Φ⟩) k
  have hcompat : ∀ {a b : ℕ}, a ≤ b → ∀ d x (hx : x ∈ (stage P' F (a + 1)).obj d)
      (hy : x ∈ (stage P' F (b + 1)).obj d),
      (seq b).1.app d ⟨x, hy⟩ = (seq a).1.app d ⟨x, hx⟩ := by
    intro a b hab
    induction hab with
    | refl => exact fun _ _ _ _ => rfl
    | step hab ih =>
      intro d x hx hy
      have hx' : x ∈ (stage P' F (_ + 1)).obj d := (Subcomplex.mem_unionProd_iff _ _ _).2
        (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp_left
          fun h => lowSquares_mono (Nat.succ_le_succ hab) d h)
      exact (hext _ _ d ⟨x, hy⟩ hx').trans (ih d x hx hx')
  obtain ⟨Φ, -, hΦ⟩ := exists_desc_family (stage P' F 1) ⊤ le_top
    (fun k => (stage P' F (k + 1)).ι) (seq 0).1 (fun k => (seq k).1)
    (fun _ _ _ => trivial)
    (fun d x _ _ => by
      obtain ⟨⟨k⟩⟩ := d
      exact ⟨k, ⟨x, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inl (mem_skeleton x.2)))⟩,
        rfl⟩)
    (fun k d x h => hcompat k.zero_le d x.1 h x.2)
    (fun a b d x y hxy _ => by
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      obtain rfl : x = y := hxy
      rcases le_total a b with h | h
      · exact (hcompat h d x hx hy).symm
      · exact hcompat h d x hy hx)
  let top : P ⊗ squares F ⟶ ((⊤ : (P ⊗ squares F).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) le_top
  refine ⟨top ≫ Φ, ?_, ?_, fun σ => ?_⟩
  · refine SSet.hom_ext fun ⟨⟨k⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : x ∈ (stage P' F (k + 1)).obj _ :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inl (mem_skeleton x.2)))
    refine (congrArg (q.app _) (hΦ k _ ⟨x, hx⟩)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (seq k).2.1 _) ⟨x, hx⟩ :)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : (x.1.1, x.2) ∈ (stage P' F 1).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.1.2)
    exact (hΦ 0 d ⟨_, hx⟩).trans ((seq 0).2.2.1 d ⟨_, hx⟩ x.1.2)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : (x.1, (constantSquares F σ).app d x.2) ∈ (stage P' F 1).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inr ⟨σ, x.2, rfl⟩))
    exact (hΦ 0 d ⟨_, hx⟩).trans ((seq 0).2.2.2 σ d x hx)

end FieldTheoryResults.DefectTriple.Squares

end
