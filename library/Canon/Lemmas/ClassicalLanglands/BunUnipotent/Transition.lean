import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor

/-!
# Torsors with a fixed induced torsor on two pieces

Let `π : Q → T` be a homomorphism with a section `i` and kernel `j : N → Q`, and `F` a `T`-torsor
on `Z` with sections `t₀`, `t₁` on two pieces of `Y → Z` that differ by `τ` on the overlap. A
`Q`-torsor on `Y` with an equivariant map to `F` and lifts of the two sections is given by a point
`g` of `N` on the overlap, the transition being `g τ`; a map between two such torsors is given by
two points `(n₀, n₁)` of `N` on the pieces with `n₀ g' τ = g τ n₁` on the overlap.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.TwoPieceFrame`: the two sections of `F`, and their maps.
* `AlgebraicGeometry.SchemeTorsor.TwoPieceFrame.IsTransition`: a torsor is given by `g`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.TwoPieceFrame.exists_isTransition`: every point of `N` occurs.
* `AlgebraicGeometry.SchemeTorsor.TwoPieceFrame.IsTransition.existsUnique_arrow`,
  `AlgebraicGeometry.SchemeTorsor.TwoPieceFrame.IsTransition.existsUnique_map`: maps are pairs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace CategoryTheory.GrpObj.RightAction

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {M N X : C} [GrpObj M] [GrpObj N]

/-- The action of `M` through a homomorphism `f : M ⟶ N`: `x m = x f(m)`. -/
def comap (f : M ⟶ N) [IsMonHom f] (a : GrpObj.RightAction N X) : GrpObj.RightAction M X :=
  .ofPoints (lift (fst X M) (snd X M ≫ f) ≫ a.act)
    (fun x => by simp [comp_lift_assoc, MonObj.one_comp, a.act_one_point])
    (fun x g h => by simp [comp_lift_assoc, MonObj.mul_comp, a.act_mul])

/-- The action through a homomorphism on points. -/
@[simp]
theorem lift_comap (f : M ⟶ N) [IsMonHom f] (a : GrpObj.RightAction N X) {S : C} (x : S ⟶ X)
    (m : S ⟶ M) : lift x m ≫ (a.comap f).act = lift x (m ≫ f) ≫ a.act := by
  show lift x m ≫ lift (fst X M) (snd X M ≫ f) ≫ a.act = _
  simp [comp_lift_assoc]

end CategoryTheory.GrpObj.RightAction

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {Q T N : Over B} [GrpObj Q] [GrpObj T]
  {Z Y Y' : Over B} {q : Y ⟶ Z} {q' : Y' ⟶ Z} {F : SchemeTorsor T Z}

/-- Sections of a torsor on two pieces of a scheme over its base, with their transition point. -/
structure TwoPieceFrame (F : SchemeTorsor T Z) (q : Y ⟶ Z) where
  /-- The first piece. -/
  piece₀ : Over B
  /-- The second piece. -/
  piece₁ : Over B
  /-- The overlap. -/
  overlap : Over B
  /-- The inclusion of the first piece. -/
  incl₀ : piece₀ ⟶ Y
  /-- The inclusion of the second piece. -/
  incl₁ : piece₁ ⟶ Y
  /-- The overlap in the first piece. -/
  res₀ : overlap ⟶ piece₀
  /-- The overlap in the second piece. -/
  res₁ : overlap ⟶ piece₁
  isPullback : IsPullback res₀ res₁ incl₀ incl₁
  isOpenPair : IsOpenPair incl₀ incl₁
  /-- The section on the first piece. -/
  sect₀ : piece₀ ⟶ F.tot
  /-- The section on the second piece. -/
  sect₁ : piece₁ ⟶ F.tot
  /-- The transition point. -/
  point : overlap ⟶ T
  sect₀_proj : sect₀ ≫ F.proj = incl₀ ≫ q
  sect₁_proj : sect₁ ≫ F.proj = incl₁ ≫ q
  transition : res₁ ≫ sect₁ = lift (res₀ ≫ sect₀) point ≫ F.act

namespace TwoPieceFrame

/-- A map of frames over a map of the schemes. -/
structure Map (c' : TwoPieceFrame F q') (c : TwoPieceFrame F q) (f : Y' ⟶ Y) where
  /-- On the first pieces. -/
  map₀ : c'.piece₀ ⟶ c.piece₀
  /-- On the second pieces. -/
  map₁ : c'.piece₁ ⟶ c.piece₁
  /-- On the overlaps. -/
  mapOverlap : c'.overlap ⟶ c.overlap
  map₀_incl : map₀ ≫ c.incl₀ = c'.incl₀ ≫ f
  map₁_incl : map₁ ≫ c.incl₁ = c'.incl₁ ≫ f
  res₀_map : c'.res₀ ≫ map₀ = mapOverlap ≫ c.res₀
  res₁_map : c'.res₁ ≫ map₁ = mapOverlap ≫ c.res₁
  map₀_sect : map₀ ≫ c.sect₀ = c'.sect₀
  map₁_sect : map₁ ≫ c.sect₁ = c'.sect₁
  map_point : mapOverlap ≫ c.point = c'.point

variable (π : Q ⟶ T) (i : T ⟶ Q) (j : N ⟶ Q)

/-- The torsor `E` with the map `h` to `F` and the lifts `e₀`, `e₁` of the sections has the
transition point `g τ` on the overlap. -/
structure IsTransition (c : TwoPieceFrame F q) (E : SchemeTorsor Q Y) (h : E.tot ⟶ F.tot)
    (e₀ : c.piece₀ ⟶ E.tot) (e₁ : c.piece₁ ⟶ E.tot) (g : c.overlap ⟶ N) : Prop where
  equivariant : E.act ≫ h = lift (fst E.tot Q ≫ h) (snd E.tot Q ≫ π) ≫ F.act
  proj : h ≫ F.proj = E.proj ≫ q
  lift₀_proj : e₀ ≫ E.proj = c.incl₀
  lift₁_proj : e₁ ≫ E.proj = c.incl₁
  lift₀_map : e₀ ≫ h = c.sect₀
  lift₁_map : e₁ ≫ h = c.sect₁
  transition : c.res₁ ≫ e₁ = lift (c.res₀ ≫ e₀) ((g ≫ j) * (c.point ≫ i)) ≫ E.act

variable {π i j}

/-- Equivariance on points. -/
theorem IsTransition.lift_act {c : TwoPieceFrame F q} {E : SchemeTorsor Q Y} {h : E.tot ⟶ F.tot}
    {e₀ : c.piece₀ ⟶ E.tot} {e₁ : c.piece₁ ⟶ E.tot} {g : c.overlap ⟶ N}
    (hc : c.IsTransition π i j E h e₀ e₁ g) {S : Over B} (x : S ⟶ E.tot) (b : S ⟶ Q) :
    lift x b ≫ E.act ≫ h = lift (x ≫ h) (b ≫ π) ≫ F.act := by
  rw [hc.equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

variable [IsMonHom π]

/-- The image of a transition point. -/
theorem transition_comp (hi : i ≫ π = 𝟙 T) (hj : j ≫ π = 1) {D : Over B} (g : D ⟶ N) (τ : D ⟶ T) :
    ((g ≫ j) * (τ ≫ i)) ≫ π = τ := by
  rw [MonObj.mul_comp, Category.assoc, Category.assoc, hi, hj, Category.comp_id, MonObj.comp_one,
    one_mul]

/-- **Every point of `N` on the overlap is the transition of a torsor over `F`.** -/
theorem exists_isTransition [Flat Q.hom] [LocallyOfFinitePresentation Q.hom]
    (hi : i ≫ π = 𝟙 T) (hj : j ≫ π = 1) (c : TwoPieceFrame F q) (g : c.overlap ⟶ N) :
    ∃ (E : SchemeTorsor Q Y) (h : E.tot ⟶ F.tot) (e₀ : c.piece₀ ⟶ E.tot)
      (e₁ : c.piece₁ ⟶ E.tot), c.IsTransition π i j E h e₀ e₁ g := by
  obtain ⟨E, e₀, e₁, he₀, he₁, hγ⟩ :=
    SchemeTorsor.exists_transition c.isPullback c.isOpenPair ((g ≫ j) * (c.point ≫ i))
  obtain ⟨h, ⟨hh, hh₀, hh₁⟩, -⟩ := SchemeTorsor.existsUnique_desc_sections E c.isPullback
    c.isOpenPair he₀ he₁ hγ (F.action.comap π) c.sect₀ c.sect₁
    (by rw [GrpObj.RightAction.lift_comap, transition_comp hi hj]; exact c.transition)
  have hh' : E.act ≫ h = lift (fst E.tot Q ≫ h) (snd E.tot Q ≫ π) ≫ F.act :=
    hh.trans (GrpObj.RightAction.lift_comap _ _ _ _)
  refine ⟨E, h, e₀, e₁, hh', ?_, he₀, he₁, hh₀, hh₁, hγ⟩
  refine SchemeTorsor.hom_ext_sections E c.isPullback c.isOpenPair he₀ he₁ hγ ?_ ?_ ?_ ?_
  · rw [reassoc_of% hh', SchemeTorsor.lift_act_proj, Category.assoc]
  · rw [← Category.assoc, ← Category.assoc, E.act_proj]
  · rw [reassoc_of% hh₀, c.sect₀_proj, reassoc_of% he₀]
  · rw [reassoc_of% hh₁, c.sect₁_proj, reassoc_of% he₁]

/-- **A torsor over `F` with lifts of the two sections has a unique transition point.** -/
theorem existsUnique_isTransition (hi : i ≫ π = 𝟙 T) (c : TwoPieceFrame F q)
    (hker : ∀ b : c.overlap ⟶ Q, b ≫ π = 1 → ∃! n : c.overlap ⟶ N, n ≫ j = b)
    {E : SchemeTorsor Q Y} {h : E.tot ⟶ F.tot}
    (hh : E.act ≫ h = lift (fst E.tot Q ≫ h) (snd E.tot Q ≫ π) ≫ F.act)
    (hq : h ≫ F.proj = E.proj ≫ q) {e₀ : c.piece₀ ⟶ E.tot} {e₁ : c.piece₁ ⟶ E.tot}
    (he₀ : e₀ ≫ E.proj = c.incl₀) (he₁ : e₁ ≫ E.proj = c.incl₁)
    (hh₀ : e₀ ≫ h = c.sect₀) (hh₁ : e₁ ≫ h = c.sect₁) :
    ∃! g : c.overlap ⟶ N, c.IsTransition π i j E h e₀ e₁ g := by
  have hp : (c.res₀ ≫ e₀) ≫ E.proj = (c.res₁ ≫ e₁) ≫ E.proj := by
    rw [Category.assoc, Category.assoc, he₀, he₁, c.isPullback.w]
  obtain ⟨γ, hγ, huniq⟩ := SchemeTorsor.existsUnique_translation E _ _ hp
  have hπ : γ ≫ π = c.point := by
    refine (SchemeTorsor.existsUnique_translation F (c.res₀ ≫ c.sect₀) (c.res₁ ≫ c.sect₁) ?_).unique
      ?_ c.transition.symm
    · rw [Category.assoc, Category.assoc, c.sect₀_proj, c.sect₁_proj, ← Category.assoc,
        c.isPullback.w, Category.assoc]
    · rw [← hh₀, ← hh₁, ← Category.assoc c.res₁, ← hγ]
      simp only [Category.assoc, hh, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  obtain ⟨g, hg, hg'⟩ := hker (γ * (c.point ≫ i)⁻¹) (by
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hi, Category.comp_id, hπ,
      mul_inv_cancel])
  refine ⟨g, ⟨hh, hq, he₀, he₁, hh₀, hh₁, ?_⟩, fun g' hg'' => hg' g' ?_⟩
  · rw [hg, inv_mul_cancel_right, hγ]
  · rw [← huniq _ hg''.transition.symm, mul_inv_cancel_right]

variable {c : TwoPieceFrame F q} {c' : TwoPieceFrame F q'} {f : Y' ⟶ Y} (m : c'.Map c f)
  {E : SchemeTorsor Q Y} {h : E.tot ⟶ F.tot} {e₀ : c.piece₀ ⟶ E.tot} {e₁ : c.piece₁ ⟶ E.tot}
  {g : c.overlap ⟶ N} {E' : SchemeTorsor Q Y'} {h' : E'.tot ⟶ F.tot}
  {e₀' : c'.piece₀ ⟶ E'.tot} {e₁' : c'.piece₁ ⟶ E'.tot} {g' : c'.overlap ⟶ N}

omit [IsMonHom π] in
/-- The second lift moved by a point, on the overlap. -/
theorem res₁_map_lift (hE : c.IsTransition π i j E h e₀ e₁ g) (n₁ : c'.piece₁ ⟶ N) :
    c'.res₁ ≫ lift (m.map₁ ≫ e₁) (n₁ ≫ j) ≫ E.act =
      lift (c'.res₀ ≫ m.map₀ ≫ e₀)
        ((m.mapOverlap ≫ g ≫ j) * (c'.point ≫ i) * (c'.res₁ ≫ n₁ ≫ j)) ≫ E.act := by
  have e₀e : c'.res₀ ≫ m.map₀ ≫ e₀ = m.mapOverlap ≫ c.res₀ ≫ e₀ := by
    rw [← Category.assoc, m.res₀_map, Category.assoc]
  rw [comp_lift_assoc, reassoc_of% m.res₁_map, hE.transition, e₀e]
  simp only [comp_lift_assoc, MonObj.comp_mul, reassoc_of% m.map_point]
  rw [← E.action.act_mul]

omit [IsMonHom π] in
/-- **A map of torsors over `F` gives a unique pair of points of `N` on the pieces.** -/
theorem IsTransition.existsUnique_arrow
    (hker₀ : ∀ b : c'.piece₀ ⟶ Q, b ≫ π = 1 → ∃! n : c'.piece₀ ⟶ N, n ≫ j = b)
    (hker₁ : ∀ b : c'.piece₁ ⟶ Q, b ≫ π = 1 → ∃! n : c'.piece₁ ⟶ N, n ≫ j = b)
    (hE : c.IsTransition π i j E h e₀ e₁ g) (hE' : c'.IsTransition π i j E' h' e₀' e₁' g')
    {u : E'.tot ⟶ E.tot} (hu : IsBaseChange E' E f u) (huh : u ≫ h = h') :
    ∃! p : (c'.piece₀ ⟶ N) × (c'.piece₁ ⟶ N),
      e₀' ≫ u = lift (m.map₀ ≫ e₀) (p.1 ≫ j) ≫ E.act ∧
      e₁' ≫ u = lift (m.map₁ ≫ e₁) (p.2 ≫ j) ≫ E.act ∧
      (c'.res₀ ≫ p.1 ≫ j) * ((g' ≫ j) * (c'.point ≫ i)) =
        (m.mapOverlap ≫ g ≫ j) * (c'.point ≫ i) * (c'.res₁ ≫ p.2 ≫ j) := by
  have key : ∀ {V V' : Over B} (v : V' ⟶ V) (e : V ⟶ E.tot) (e' : V' ⟶ E'.tot) (a : V ⟶ Y)
      (a' : V' ⟶ Y') (s : V ⟶ F.tot) (s' : V' ⟶ F.tot), e ≫ E.proj = a → e' ≫ E'.proj = a' →
      v ≫ a = a' ≫ f → e ≫ h = s → e' ≫ h' = s' → v ≫ s = s' →
      (∀ b : V' ⟶ Q, b ≫ π = 1 → ∃! n : V' ⟶ N, n ≫ j = b) →
      ∃! n : V' ⟶ N, e' ≫ u = lift (v ≫ e) (n ≫ j) ≫ E.act := by
    intro V V' v e e' a a' s s' he he' hv hs hs' hvs hker
    have hp : (v ≫ e) ≫ E.proj = (e' ≫ u) ≫ E.proj := by
      rw [Category.assoc, he, hv, Category.assoc, hu.isPullback.w, reassoc_of% he']
    obtain ⟨b, hb, hb'⟩ := SchemeTorsor.existsUnique_translation E _ _ hp
    obtain ⟨n, hn, hn'⟩ := hker b (by
      refine (SchemeTorsor.existsUnique_translation F s' s' rfl).unique ?_ (F.action.act_one_point s')
      conv_rhs => rw [← hs', ← huh, ← Category.assoc, ← hb]
      rw [Category.assoc, hE.lift_act, Category.assoc, hs, hvs])
    refine ⟨n, ?_, fun n' hn'' => hn' n' (hb' _ hn''.symm)⟩
    show e' ≫ u = lift (v ≫ e) (n ≫ j) ≫ E.act
    rw [hn]
    exact hb.symm
  obtain ⟨n₀, hn₀, hn₀'⟩ := key m.map₀ e₀ e₀' _ _ _ _ hE.lift₀_proj hE'.lift₀_proj m.map₀_incl
    hE.lift₀_map hE'.lift₀_map m.map₀_sect hker₀
  obtain ⟨n₁, hn₁, hn₁'⟩ := key m.map₁ e₁ e₁' _ _ _ _ hE.lift₁_proj hE'.lift₁_proj m.map₁_incl
    hE.lift₁_map hE'.lift₁_map m.map₁_sect hker₁
  refine ⟨(n₀, n₁), ⟨hn₀, hn₁, ?_⟩, fun p hp => Prod.ext (hn₀' _ hp.1) (hn₁' _ hp.2.1)⟩
  refine (SchemeTorsor.existsUnique_translation E (c'.res₀ ≫ m.map₀ ≫ e₀)
    (c'.res₁ ≫ e₁' ≫ u) ?_).unique ?_ ?_
  · simp only [Category.assoc, hE.lift₀_proj, m.map₀_incl, hu.isPullback.w,
      reassoc_of% hE'.lift₁_proj, reassoc_of% c'.isPullback.w]
  · rw [reassoc_of% hE'.transition, hu.act, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc, hn₀, comp_lift_assoc, ← E.action.act_mul]
  · rw [hn₁, res₁_map_lift m hE]

/-- **A pair of points of `N` related by the transitions gives a unique map of the torsors.** -/
theorem IsTransition.existsUnique_map [Flat Q.hom] [LocallyOfFinitePresentation Q.hom]
    (hj : j ≫ π = 1) (hE : c.IsTransition π i j E h e₀ e₁ g)
    (hE' : c'.IsTransition π i j E' h' e₀' e₁' g') (n₀ : c'.piece₀ ⟶ N) (n₁ : c'.piece₁ ⟶ N)
    (hn : (c'.res₀ ≫ n₀ ≫ j) * ((g' ≫ j) * (c'.point ≫ i)) =
      (m.mapOverlap ≫ g ≫ j) * (c'.point ≫ i) * (c'.res₁ ≫ n₁ ≫ j)) :
    ∃! u : E'.tot ⟶ E.tot, IsBaseChange E' E f u ∧ u ≫ h = h' ∧
      e₀' ≫ u = lift (m.map₀ ≫ e₀) (n₀ ≫ j) ≫ E.act ∧
      e₁' ≫ u = lift (m.map₁ ≫ e₁) (n₁ ≫ j) ≫ E.act := by
  obtain ⟨u, ⟨hu, hu₀, hu₁⟩, huniq⟩ := SchemeTorsor.existsUnique_desc_sections E' c'.isPullback
    c'.isOpenPair hE'.lift₀_proj hE'.lift₁_proj hE'.transition E.action
    (lift (m.map₀ ≫ e₀) (n₀ ≫ j) ≫ E.act) (lift (m.map₁ ≫ e₁) (n₁ ≫ j) ≫ E.act) (by
      rw [res₁_map_lift m hE, ← hn, comp_lift_assoc, E.action.act_mul])
  have hproj : u ≫ E.proj = E'.proj ≫ f := by
    refine SchemeTorsor.hom_ext_sections E' c'.isPullback c'.isOpenPair hE'.lift₀_proj
      hE'.lift₁_proj hE'.transition ?_ ?_ ?_ ?_
    · rw [reassoc_of% hu, E.act_proj, lift_fst_assoc, Category.assoc]
    · rw [← Category.assoc, ← Category.assoc, E'.act_proj]
    · rw [reassoc_of% hu₀, E.act_proj, lift_fst_assoc, Category.assoc, hE.lift₀_proj, m.map₀_incl,
        reassoc_of% hE'.lift₀_proj]
    · rw [reassoc_of% hu₁, E.act_proj, lift_fst_assoc, Category.assoc, hE.lift₁_proj, m.map₁_incl,
        reassoc_of% hE'.lift₁_proj]
  have huh : u ≫ h = h' := by
    refine (SchemeTorsor.existsUnique_desc_sections E' c'.isPullback c'.isOpenPair hE'.lift₀_proj
      hE'.lift₁_proj hE'.transition (F.action.comap π) c'.sect₀ c'.sect₁ ?_).unique ⟨?_, ?_, ?_⟩
      ⟨?_, hE'.lift₀_map, hE'.lift₁_map⟩
    · rw [← hE'.lift₁_map, reassoc_of% hE'.transition, hE'.lift_act, Category.assoc,
        hE'.lift₀_map, GrpObj.RightAction.lift_comap]
    · rw [reassoc_of% hu, hE.lift_act, GrpObj.RightAction.lift_comap, Category.assoc]
    · rw [reassoc_of% hu₀, hE.lift_act, Category.assoc, hE.lift₀_map, m.map₀_sect, Category.assoc,
        hj, MonObj.comp_one, F.action.act_one_point]
    · rw [reassoc_of% hu₁, hE.lift_act, Category.assoc, hE.lift₁_map, m.map₁_sect, Category.assoc,
        hj, MonObj.comp_one, F.action.act_one_point]
    · rw [hE'.equivariant, GrpObj.RightAction.lift_comap]
  exact ⟨u, ⟨.of_equivariant hproj hu, huh, hu₀, hu₁⟩,
    fun v hv => huniq v ⟨hv.1.act, hv.2.2.1, hv.2.2.2⟩⟩

end TwoPieceFrame

end AlgebraicGeometry.SchemeTorsor
