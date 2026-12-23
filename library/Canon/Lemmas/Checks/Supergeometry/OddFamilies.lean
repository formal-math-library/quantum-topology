/-
Constructions of families of odd lines.
-/
import Canon.Lemmas.Supergeometry.HomCover
import Canon.Lemmas.Supergeometry.OddFrames
import Canon.Lemmas.Supergeometry.OddLocal
import Canon.Lemmas.Supergeometry.OddUnion

/-!
# Constructions of families of odd lines

## Main definitions

* `Checks.coveringLine q`: the product of the odd line with a supermanifold that is locally
  isomorphic to the parameters.
-/

open TopologicalSpace Set Supermanifold
open SuperCommAlgebra (OddIsometry ThetaPair)

noncomputable section

universe u

namespace Checks

variable {L M N S S' T : Supermanifold.{u}}

theorem restrict_oddTheta {U V : Opens S.space} (h : U ≤ V) :
    (oddLine S).restrict h (oddTheta V) = oddTheta U :=
  ThetaPair.ext (map_zero (S.restrict h).toAlgHom) (map_one (S.restrict h).toAlgHom)

theorem oddLineProj_onGlobal (a : S.functions ⊤) :
    (oddLineProj S).onGlobal a = (S.functions ⊤).inclOdd a :=
  (oddLine S).restrict_refl _ _

theorem pullback_pullback (c : OddChart N) (f : Hom M N) (g : Hom L M) :
    (c.pullback f).pullback g = c.pullback (f.comp g) := rfl

/-- The coordinate `θ` on an open part of `E × ℝ^{0|1}`. -/
def thetaChart {E : Supermanifold.{u}} (U : Opens E.space) : OddChart (oddLine E) :=
  ⟨U, oddTheta U, oddTheta_mem U⟩

theorem isometricAt_thetaChart {E : Supermanifold.{u}} (p : Hom (oddLine E) S)
    {U U' : Opens E.space} {x : E.space} (h : x ∈ U) (h' : x ∈ U') :
    (thetaChart U).IsometricAt p (thetaChart U') x :=
  OddChart.isometricAt_of_eq p (W := U ⊓ U') inf_le_left inf_le_right ⟨h, h'⟩
    ((restrict_oddTheta _).trans (restrict_oddTheta _).symm)

/-- Over an open embedding the coordinate `θ` is a chart. -/
theorem isOpenEmbedding_thetaChart {E : Supermanifold.{u}} {q : Hom E S} {U : Opens E.space}
    (hU : q.IsOpenEmbeddingOn U) : (thetaChart U).IsOpenEmbedding (q.comp (oddLineProj E)) := by
  refine ⟨hU.1, fun T f η hf => ?_⟩
  obtain ⟨g, ⟨hg, hgf⟩, hu⟩ := hU.2 T f hf
  refine ⟨toOddLine g η, ⟨hg, ?_, toOddLine_pullback_theta g η U⟩, fun k hk => ?_⟩
  · exact (congrArg q.comp (oddLineProj_comp_toOddLine g η)).trans hgf
  · have e : (oddLineProj E).comp k = g := hu _ ⟨hk.1, hk.2.1⟩
    refine oddLine_hom_ext (e.trans (oddLineProj_comp_toOddLine g η).symm) ?_
    have h : k.pullback U (oddTheta U) = T.restrict le_top η.1 := hk.2.2
    have hT : (⊤ : Opens T.space) ≤ Opens.comap k.toContinuousMap U := fun t _ => hk.1 t
    refine Eq.trans ?_ (toOddLine_onGlobal g η).symm
    refine Eq.trans ?_ ((congrArg (T.restrict hT) h).trans
      ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)))
    rw [← restrict_oddTheta (le_top : U ≤ ⊤)]
    exact ((congrArg (T.restrict hT) (k.pullback_restrict le_top _)).trans
      (T.restrict_restrict _ _ _)).symm

/-- The product of the odd line with a supermanifold `E` that is locally isomorphic to the parameter
space. -/
def coveringLine {E : Supermanifold.{u}} (q : Hom E S)
    (hq : ∀ x, ∃ U : Opens E.space, x ∈ U ∧ q.IsOpenEmbeddingOn U) : OddFamily S where
  total := oddLine E
  proj := q.comp (oddLineProj E)
  atlas := thetaChart '' {U | q.IsOpenEmbeddingOn U}
  isOpenEmbedding := by
    rintro _ ⟨U, hU, rfl⟩
    exact isOpenEmbedding_thetaChart hU
  exists_chart x := by
    obtain ⟨U, hx, hU⟩ := hq x
    exact ⟨_, ⟨U, hU, rfl⟩, hx⟩
  isometricAt := by
    rintro _ ⟨U, -, rfl⟩ _ ⟨U', -, rfl⟩ x hx hx'
    exact isometricAt_thetaChart _ hx hx'

/-- The part of a chart in an open subset. -/
theorem isOpenEmbedding_sub {p : Hom M S} {c : OddChart M} (hc : c.IsOpenEmbedding p)
    (U : Opens M.space) : (c.pullback (M.incl U)).IsOpenEmbedding (p.comp (M.incl U)) := by
  have hi : Topology.IsOpenEmbedding fun y : (c.pullback (M.incl U)).domain =>
      (⟨y.1.1, y.2⟩ : c.domain) := by
    refine .of_continuous_injective_isOpenMap
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      (fun y z h => Subtype.ext (Subtype.ext (congrArg (fun w : c.domain => w.1) h))) fun W hW => ?_
    obtain ⟨W', hW', rfl⟩ := hW
    obtain ⟨W'', hW'', rfl⟩ := hW'
    convert (hW''.inter U.2).preimage continuous_subtype_val using 1
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨hz, z.1.2⟩, fun hy => ⟨⟨⟨y.1, hy.2⟩, y.2⟩, hy.1, rfl⟩⟩
  refine ⟨hc.1.comp hi, fun T f η hf => ?_⟩
  obtain ⟨g, ⟨hg, hgp, hgη⟩, hu⟩ := hc.2 T f η fun t => by
    obtain ⟨x, hx, e⟩ := hf t
    exact ⟨x.1, hx, e⟩
  have hU : ∀ t, g.toContinuousMap t ∈ U := fun t => by
    obtain ⟨x, hx, e⟩ := hf t
    have e' : x.1 = g.toContinuousMap t := congrArg (fun w : c.domain => w.1) (hc.1.injective
      (a₁ := ⟨x.1, hx⟩) (a₂ := ⟨g.toContinuousMap t, hg t⟩)
        (e.trans (congrArg (fun k : Hom T S => k.toContinuousMap t) hgp).symm))
    exact e' ▸ x.2
  have key : ∀ k : Hom T M, k = g → (∀ t, k.toContinuousMap t ∈ c.domain) ∧ p.comp k = f ∧
      (c.pullback k).coord = T.restrict le_top η.1 := by
    rintro _ rfl
    exact ⟨hg, hgp, hgη⟩
  refine ⟨g.lift hU, key _ (incl_comp_lift g hU), fun g' hg' => incl_comp_injective ?_⟩
  rw [incl_comp_lift]
  exact hu ((M.incl U).comp g') hg'

theorem subImage_le {U : Opens M.space} (W : Opens U) : subImage W ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- A part of the domain of a chart that is mapped bijectively to the open set `V` of parameters is
isomorphic to `V × ℝ^{0|1}`. -/
theorem exists_iso {p : Hom M S} {c : OddChart M} (hc : c.IsOpenEmbedding p) {U : Opens M.space}
    (hU : U ≤ c.domain) {V : Opens S.space}
    (hV : p.toContinuousMap '' (U : Set M.space) = V) :
    ∃ (g : Hom (oddLine (S.sub V)) (M.sub U)) (f : Hom (M.sub U) (S.sub V))
      (η : ((M.sub U).functions ⊤).oddPart), (S.incl V).comp f = p.comp (M.incl U) ∧
        η.1 = M.restrict ((subImage_le ⊤).trans hU) c.coord ∧
          g.comp (toOddLine f η) = .id _ ∧ (toOddLine f η).comp g = .id _ := by
  have hUV (x : U) : p.comp (M.incl U) x ∈ V := hV.subset ⟨x.1, x.2, rfl⟩
  have hinj {x y : M.space} (hx : x ∈ c.domain) (hy : y ∈ c.domain)
      (e : p.toContinuousMap x = p.toContinuousMap y) : x = y :=
    congrArg Subtype.val (hc.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e)
  let η : ((M.sub U).functions ⊤).oddPart := ⟨M.restrict ((subImage_le ⊤).trans hU) c.coord,
    ((M.restrict _).map_parity _).symm.trans ((congrArg _ c.2.2).trans
      (map_neg (M.restrict _).toAlgHom _))⟩
  let f := (p.comp (M.incl U)).lift hUV
  obtain ⟨g, ⟨hg, hgp, hgθ⟩, -⟩ := hc.2 (oddLine (S.sub V)) ((S.incl V).comp (oddLineProj _))
    ⟨oddTheta ⊤, oddTheta_mem ⊤⟩ fun t => by
      obtain ⟨x, hx, e⟩ := hV.superset t.2
      exact ⟨x, hU hx, e⟩
  have hgU (t) : g.toContinuousMap t ∈ U := by
    obtain ⟨x, hx, e⟩ := hV.superset t.2
    have : p.toContinuousMap (g.toContinuousMap t) = t.1 :=
      congrArg (fun k : Hom (oddLine (S.sub V)) S => k.toContinuousMap t) hgp
    exact hinj (hU hx) (hg t) (e.trans this.symm) ▸ hx
  have hf : (S.incl V).comp f = p.comp (M.incl U) := incl_comp_lift _ _
  let k := toOddLine f η
  have hk : g.comp k = M.incl U := by
    refine (hc.2 (M.sub U) (p.comp (M.incl U)) η fun x => ⟨x.1, hU x.2, rfl⟩).unique
      ⟨fun x => hg _, ?_, ?_⟩ ⟨fun x => hU x.2, rfl, (M.restrict_restrict _ _ _).symm⟩
    · refine (congrArg (Hom.comp · k) hgp).trans ?_
      exact (congrArg (S.incl V).comp (oddLineProj_comp_toOddLine f η)).trans hf
    · refine (congrArg (k.pullback _) hgθ).trans ((k.pullback_restrict _ _).trans ?_)
      refine (congrArg ((M.sub U).restrict _) (toOddLine_pullback_theta f η ⊤)).trans ?_
      exact (M.sub U).restrict_restrict _ _ _
  refine ⟨g.lift hgU, f, η, hf, rfl, incl_comp_injective ?_, oddLine_hom_ext ?_ ?_⟩
  · exact (congrArg (Hom.comp · k) (incl_comp_lift g hgU)).trans hk
  · refine (congrArg (Hom.comp · (g.lift hgU)) (oddLineProj_comp_toOddLine f η)).trans
      (incl_comp_injective ((congrArg (Hom.comp · (g.lift hgU)) hf).trans ?_))
    exact (congrArg p.comp (incl_comp_lift g hgU)).trans hgp
  · let T := oddLine (S.sub V)
    refine (congrArg (T.restrict _) ((congrArg ((g.lift hgU).pullback _)
      (toOddLine_pullback_theta f η ⊤)).trans (((g.lift hgU).pullback_restrict _ _).trans
        (congrArg (T.restrict _) (congrArg (T.restrict _) ((g.pullback_restrict _ _).trans
          (congrArg (T.restrict _) hgθ))))))).trans ?_
    exact ((T.restrict_restrict _ _ _).trans ((T.restrict_restrict _ _ _).trans
      ((T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _))))

theorem bijective_restrict_of_le {U V : Opens S.space} (h : U ≤ V) (h' : V ≤ U) :
    Function.Bijective (S.restrict h) := by
  obtain rfl := le_antisymm h h'
  exact ⟨fun a b e => (S.restrict_refl U a).symm.trans (e.trans (S.restrict_refl U b)),
    fun a => ⟨a, S.restrict_refl U a⟩⟩

theorem toOddLine_onGlobal_mk (f : Hom M S) (η : (M.functions ⊤).oddPart) (a b : S.functions ⊤) :
    (toOddLine f η).onGlobal (ThetaPair.mk a b) = f.onGlobal a + η.1 * f.onGlobal b := by
  refine (map_add (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· + ·) rfl ?_)
  refine (map_mul (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· * ·) ?_ rfl)
  exact (M.restrict_restrict _ _ _).trans (M.restrict_refl _ _)

/-- On a part of the domain of a chart that is mapped bijectively to the open set `V` of parameters
each function is `a + θ b` for exactly one pair of functions `a` and `b` on `V`. -/
theorem bijective_add_mul {p : Hom M S} {c : OddChart M} (hc : c.IsOpenEmbedding p)
    {U : Opens M.space} (hU : U ≤ c.domain) {V : Opens S.space}
    (hV : p.toContinuousMap '' (U : Set M.space) = V) (hUV : U ≤ Opens.comap p.toContinuousMap V) :
    Function.Bijective fun ab : S.functions V × S.functions V =>
      M.restrict hUV (p.pullback V ab.1) +
        M.restrict hU c.coord * M.restrict hUV (p.pullback V ab.2) := by
  obtain ⟨g, f, η, hf, hη, hgk, hkg⟩ := exists_iso hc hU hV
  have hs : V ≤ subImage (⊤ : Opens V) := fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
  have hs' : U ≤ subImage (⊤ : Opens U) := fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
  have e (a : S.functions V) : f.onGlobal (S.restrict (subImage_le ⊤) a) =
      M.restrict (subImage_le ⊤) (M.restrict hUV (p.pullback V a)) := by
    have h : (⊤ : Opens U) ≤ Opens.comap ((S.incl V).comp f).toContinuousMap V := fun x _ =>
      (f.toContinuousMap x).2
    have h' : (⊤ : Opens U) ≤ Opens.comap (p.comp (M.incl U)).toContinuousMap V := fun x _ =>
      hUV x.2
    have k := Hom.restrict_pullback_congr hf h h' a
    refine Eq.trans ?_
      (k.trans ((M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm))
    refine Eq.trans ?_ (congrArg ((M.sub U).restrict h) ((congrArg (f.pullback _)
      (S.restrict_restrict _ (subImage_le ⊤) a)).symm.trans (f.pullback_restrict le_top _))).symm
    exact ((M.sub U).restrict_restrict _ _ _).symm
  have e' (a b : S.functions V) : M.restrict (subImage_le ⊤) (M.restrict hUV (p.pullback V a) +
      M.restrict hU c.coord * M.restrict hUV (p.pullback V b)) = (toOddLine f η).onGlobal
        (ThetaPair.mk (S.restrict (subImage_le ⊤) a) (S.restrict (subImage_le ⊤) b)) := by
    refine Eq.trans ?_ (toOddLine_onGlobal_mk f η _ _).symm
    refine (map_add (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· + ·) (e a).symm ?_)
    refine (map_mul (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· * ·) ?_ (e b).symm)
    exact (M.restrict_restrict _ _ _).trans hη.symm
  have hk : Function.Bijective (toOddLine f η).onGlobal := by
    have hi {N : Supermanifold.{u}} (x : N.functions ⊤) : (Hom.id N).onGlobal x = x :=
      N.restrict_refl _ x
    refine Function.bijective_iff_has_inverse.2 ⟨g.onGlobal, fun x => ?_, fun x => ?_⟩
    · exact (onGlobal_comp _ g x).symm.trans ((congrArg (fun k : Hom _ _ => k.onGlobal x) hkg).trans
        (hi x))
    · exact (onGlobal_comp g _ x).symm.trans ((congrArg (fun k : Hom _ _ => k.onGlobal x) hgk).trans
        (hi x))
  have hb := bijective_restrict_of_le (S := S) (subImage_le ⊤) hs
  refine (Function.Bijective.of_comp_iff' (bijective_restrict_of_le (S := M) (subImage_le ⊤) hs')
    _).1 ?_
  refine (congrArg Function.Bijective (funext fun ab : S.functions V × S.functions V =>
    (e' ab.1 ab.2).symm)).mp (hk.comp (hb.prodMap hb))

theorem isOpen_image {p : Hom M S} {c : OddChart M} (hc : c.IsOpenEmbedding p) {D : Opens M.space}
    (h : D ≤ c.domain) : IsOpen (p.toContinuousMap '' (D : Set M.space)) := by
  have e : p.toContinuousMap '' (D : Set M.space) =
      (fun y : c.domain => p.toContinuousMap y.1) '' (Subtype.val ⁻¹' (D : Set M.space)) :=
    Set.ext fun s => ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, h hy⟩, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y.1, hy, e⟩⟩
  exact e ▸ hc.1.isOpenMap _ (D.2.preimage continuous_subtype_val)

theorem restrict_restrict_pullback (p : Hom M S) {U V : Opens S.space} {D W : Opens M.space}
    (hD : D ≤ Opens.comap p.toContinuousMap U) (i : W ≤ D) (j : V ≤ U)
    (hW : W ≤ Opens.comap p.toContinuousMap V) (a : S.functions U) :
    M.restrict i (M.restrict hD (p.pullback U a)) =
      M.restrict hW (p.pullback V (S.restrict j a)) :=
  (M.restrict_restrict _ _ _).trans ((congrArg (M.restrict hW) (p.pullback_restrict j a)).trans
    (M.restrict_restrict _ _ _)).symm

/-- On a part of the overlap of two charts there is exactly one isometry, depending on the
parameters of its points, that sends one coordinate to the other. -/
theorem existsUnique_isometry {p : Hom M S} {c c' : OddChart M} (hc : c.IsOpenEmbedding p)
    {D : Opens M.space} (h : D ≤ c.domain) (h' : D ≤ c'.domain)
    (hi : ∀ y ∈ D, c.IsometricAt p c' y) {U : Opens S.space}
    (hU : p.toContinuousMap '' (D : Set M.space) = U) (hD : D ≤ Opens.comap p.toContinuousMap U) :
    ∃! g : OddIsometry (S.functions U), M.restrict h' c'.coord =
      M.restrict hD (p.pullback U g.translation) +
        M.restrict hD (p.pullback U g.sign) * M.restrict h c.coord := by
  obtain ⟨⟨a, b⟩, e, hu⟩ := (bijective_add_mul hc h hU hD).existsUnique (M.restrict h' c'.coord)
  have hloc : ∀ s ∈ U, ∃ (V : Opens S.space) (hV : V ≤ U) (g : OddIsometry (S.functions V)), s ∈ V ∧
      S.restrict hV a = g.translation ∧ S.restrict hV b = g.sign := fun s hs => by
    obtain ⟨y, hy, rfl⟩ := hU.superset hs
    obtain ⟨V₀, g, W, i, i', hV₀, hyW, e'⟩ := hi y hy
    let V : Opens S.space := ⟨_, isOpen_image hc (D := D ⊓ W) (inf_le_left.trans h)⟩
    have hVU : V ≤ U := (image_mono (inter_subset_left)).trans hU.subset
    have hV : V ≤ V₀ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hV₀ hx.2
    have hDV : D ⊓ W ≤ Opens.comap p.toContinuousMap V := fun x hx => ⟨x, hx, rfl⟩
    have k := (bijective_add_mul hc (inf_le_left.trans h) (U := D ⊓ W) (V := V) rfl hDV).1
      (a₁ := (S.restrict hVU a, S.restrict hVU b))
      (a₂ := (S.restrict hV g.translation, S.restrict hV g.sign)) ?_
    · exact ⟨V, hVU, g.map (S.restrict hV), ⟨y, ⟨hy, hyW⟩, rfl⟩, congrArg Prod.fst k,
        congrArg Prod.snd k⟩
    · have h₁ := congrArg (M.restrict (inf_le_left : D ⊓ W ≤ D)) e
      have h₂ := congrArg (M.restrict (inf_le_right : D ⊓ W ≤ W)) e'
      have hs : (M.functions (D ⊓ W)).parity
          (M.restrict hDV (p.pullback V (S.restrict hV g.sign))) =
          M.restrict hDV (p.pullback V (S.restrict hV g.sign)) := by
        refine ((M.restrict hDV).map_parity _).symm.trans (congrArg _ ?_)
        refine ((p.pullback V).map_parity _).symm.trans (congrArg _ ?_)
        exact ((S.restrict hV).map_parity _).symm.trans (congrArg _ g.parity_sign)
      refine Eq.trans ?_ (h₁.trans ((M.restrict_restrict _ _ _).trans
        ((M.restrict_restrict _ _ _).symm.trans (h₂.trans ?_))))
      · refine Eq.symm ((map_add (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· + ·)
          (restrict_restrict_pullback p hD _ hVU hDV a) ?_))
        exact (map_mul (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· * ·)
          (M.restrict_restrict _ _ _) (restrict_restrict_pullback p hD _ hVU hDV b))
      · refine (map_add (M.restrict _).toAlgHom _ _).trans (congrArg₂ (· + ·)
          (restrict_restrict_pullback p hV₀ _ hV hDV _) ?_)
        refine (map_mul (M.restrict _).toAlgHom _ _).trans ((congrArg₂ (· * ·)
          (restrict_restrict_pullback p hV₀ _ hV hDV _) (M.restrict_restrict _ _ _)).trans ?_)
        exact (M.functions _).even_comm _ _ hs
  have ha : (S.functions U).parity a = -a := eq_of_locally_eq fun s hs => by
    obtain ⟨V, hV, g, hsV, ea, -⟩ := hloc s hs
    refine ⟨V, hV, hsV, ((S.restrict hV).map_parity a).trans ?_⟩
    rw [ea, g.parity_translation, ← ea]
    exact (map_neg (S.restrict hV).toAlgHom a).symm
  have hb : (S.functions U).parity b = b := eq_of_locally_eq fun s hs => by
    obtain ⟨V, hV, g, hsV, -, eb⟩ := hloc s hs
    refine ⟨V, hV, hsV, ((S.restrict hV).map_parity b).trans ?_⟩
    rw [eb, g.parity_sign]
  have hb' : b * b = 1 := eq_of_locally_eq fun s hs => by
    obtain ⟨V, hV, g, hsV, -, eb⟩ := hloc s hs
    refine ⟨V, hV, hsV, (map_mul (S.restrict hV).toAlgHom b b).trans ?_⟩
    exact (congrArg₂ (· * ·) eb eb).trans (g.sign_mul_sign.trans
      (map_one (S.restrict hV).toAlgHom).symm)
  have hcomm (g : OddIsometry (S.functions U)) : M.restrict h c.coord *
      M.restrict hD (p.pullback U g.sign) = M.restrict hD (p.pullback U g.sign) *
        M.restrict h c.coord := by
    refine ((M.functions D).even_comm _ _ ?_).symm
    refine ((M.restrict hD).map_parity _).symm.trans (congrArg _ ?_)
    exact ((p.pullback U).map_parity _).symm.trans (congrArg _ g.parity_sign)
  refine ⟨.ofParts b a hb hb' ha, e.symm.trans (congrArg (_ + ·) (hcomm (.ofParts b a hb hb' ha))),
    fun g hg => ?_⟩
  have k := hu (g.translation, g.sign) ((congrArg (_ + ·) (hcomm g)).trans hg.symm)
  exact OddIsometry.ext (congrArg Prod.snd k) (congrArg Prod.fst k)

section Values

variable {p : Hom M S} {c c' : OddChart M} (hc : c.IsOpenEmbedding p) {U : Opens M.space}

include hc

/-- The coordinate of a chart is nowhere zero. -/
theorem restrict_coord_ne_zero (hU : U ≤ c.domain) {y : M.space} (hy : y ∈ U) :
    M.restrict hU c.coord ≠ 0 := fun h0 => by
  let V : Opens S.space := ⟨_, isOpen_image hc hU⟩
  have hUV : U ≤ Opens.comap p.toContinuousMap V := fun x hx => ⟨x, hx, rfl⟩
  have k := (bijective_add_mul hc hU (V := V) rfl hUV).1 (a₁ := (0, 1)) (a₂ := (0, 0))
    (congrArg (_ + ·) ((congrArg (· * _) h0).trans ((zero_mul _).trans
      ((zero_mul _).symm.trans (congrArg (· * _) h0.symm)))))
  have e := congrArg (S.evalAt (⟨p.toContinuousMap y, hUV hy⟩ : V)) (congrArg Prod.snd k)
  rw [map_one, map_zero] at e
  exact one_ne_zero e

/-- If `s θ` is isometric to the coordinate `θ` of a chart, then `s` is one or minus one. -/
theorem eq_one_or_neg_one (hU : U ≤ c.domain) (hU' : U ≤ c'.domain)
    (hi : ∀ y ∈ U, c.IsometricAt p c' y) {y : M.space} (hy : y ∈ U) {s : ℝ}
    (h : M.restrict hU' c'.coord = s • M.restrict hU c.coord) : s = 1 ∨ s = -1 := by
  let V : Opens S.space := ⟨_, isOpen_image hc hU⟩
  have hUV : U ≤ Opens.comap p.toContinuousMap V := fun x hx => ⟨x, hx, rfl⟩
  obtain ⟨g, hg, -⟩ := existsUnique_isometry hc hU hU' hi (U := V) rfl hUV
  have hcomm : M.restrict hUV (p.pullback V g.sign) * M.restrict hU c.coord =
      M.restrict hU c.coord * M.restrict hUV (p.pullback V g.sign) := by
    refine (M.functions U).even_comm _ _ ?_
    refine ((M.restrict hUV).map_parity _).symm.trans (congrArg _ ?_)
    exact ((p.pullback V).map_parity _).symm.trans (congrArg _ g.parity_sign)
  have k := (bijective_add_mul hc hU (V := V) rfl hUV).1 (a₁ := (g.translation, g.sign))
    (a₂ := (0, algebraMap ℝ _ s)) ((congrArg (_ + ·) hcomm.symm).trans (hg.symm.trans (h.trans ?_)))
  · have ks : g.sign = algebraMap ℝ _ s := congrArg Prod.snd k
    have e := congrArg (S.evalAt (⟨p.toContinuousMap y, hUV hy⟩ : V)) g.sign_mul_sign
    rw [map_mul, map_one, ks, AlgHom.commutes] at e
    exact mul_self_eq_one_iff.1 e
  · have h₀ : M.restrict hUV (p.pullback V 0) = 0 :=
      (congrArg (M.restrict hUV) (map_zero (p.pullback V).toAlgHom)).trans
        (map_zero (M.restrict hUV).toAlgHom)
    have h₁ : M.restrict hUV (p.pullback V (algebraMap ℝ _ s)) = algebraMap ℝ _ s :=
      (congrArg (M.restrict hUV) ((p.pullback V).toAlgHom.commutes s)).trans
        ((M.restrict hUV).toAlgHom.commutes s)
    refine Eq.symm ((congrArg₂ (fun a b => a + _ * b) h₀ h₁).trans ((zero_add _).trans ?_))
    rw [← Algebra.commutes, Algebra.smul_def]

end Values

/-- The charts of a family and all charts that are isometric to them. -/
def maximal (Y : OddFamily S) : OddFamily S where
  total := Y.total
  proj := Y.proj
  atlas := {c | c.IsOpenEmbedding Y.proj ∧ ∀ d ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ d.domain →
    c.IsometricAt Y.proj d y}
  isOpenEmbedding _ h := h.1
  exists_chart y := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y
    exact ⟨c, ⟨Y.isOpenEmbedding c hc, Y.isometricAt c hc⟩, hy⟩
  isometricAt c hc c' hc' y hy hy' := by
    obtain ⟨d, hd, hyd⟩ := Y.exists_chart y
    exact (hc.2 d hd y hy hyd).trans (hc'.2 d hd y hy' hyd).symm

/-- An open part of a family. -/
def part (Y : OddFamily S) (U : Opens Y.total.space) : OddFamily S where
  total := Y.total.sub U
  proj := Y.proj.comp (Y.total.incl U)
  atlas := (OddChart.pullback · (Y.total.incl U)) '' Y.atlas
  isOpenEmbedding := by
    rintro _ ⟨c, hc, rfl⟩
    exact isOpenEmbedding_sub (Y.isOpenEmbedding c hc) U
  exists_chart y :=
    let ⟨c, hc, hy⟩ := Y.exists_chart y.1
    ⟨_, ⟨c, hc, rfl⟩, hy⟩
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy hy'
    exact OddChart.IsometricAt.map (φ := Y.total.incl U) (f := .id S) rfl
      (Y.isometricAt c hc c' hc' y.1 hy hy')

/-- The inclusion of an open part of a family. -/
def partIncl (Y : OddFamily S) (U : Opens Y.total.space) :
    OddFamily.Isometry (.id S) (part Y U) Y where
  map := Y.total.incl U
  proj_comp := rfl
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ c' hc' y hy hy'
    exact OddChart.IsometricAt.map (φ := Y.total.incl U) (f := .id S) rfl
      (Y.isometricAt c hc c' hc' y.1 hy hy')

section Flat

variable {P : Supermanifold.{u}} {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X]
  (d : Covering P G X) (χ : G →* ℤˣ)

/-- The constant isometry `θ ↦ ε θ`. -/
def signIsometry (A : SuperCommAlgebra.{u}) (ε : ℤˣ) : OddIsometry A :=
  .ofParts ((ε : ℤ) : A) 0 (map_intCast A.parity _) (by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]) ((map_zero _).trans neg_zero.symm)

theorem signIsometry_one (A : SuperCommAlgebra.{u}) : signIsometry A 1 = 1 :=
  OddIsometry.ext Int.cast_one rfl

theorem signIsometry_mul (A : SuperCommAlgebra.{u}) (ε ε' : ℤˣ) :
    signIsometry A (ε * ε') = signIsometry A ε * signIsometry A ε' :=
  OddIsometry.ext (Int.cast_mul _ _) ((mul_zero _).symm.trans (zero_add _).symm)

theorem signIsometry_map {A B : SuperCommAlgebra.{u}} (f : SuperCommAlgebra.Hom A B) (ε : ℤˣ) :
    (signIsometry A ε).map f = signIsometry B ε :=
  OddIsometry.ext (map_intCast f.toAlgHom _) (map_zero f.toAlgHom)

theorem oddLineMap_pullback_theta {E : Supermanifold.{u}} (c : Hom E S) (ε : ℤˣ)
    (V : Opens S.space) : (oddLineMap c (signIsometry _ ε)).pullback V (oddTheta V) =
      ((ε : ℤ) : (oddLine E).functions (Opens.comap c.toContinuousMap V)) * oddTheta _ := by
  refine (congrArg (OddIsometry.substitute _) (SuperCommAlgebra.adjoinOdd_theta _)).trans ?_
  rw [signIsometry_map, OddIsometry.substitute_theta]
  let A := E.functions (Opens.comap c.toContinuousMap V)
  refine Eq.trans (ThetaPair.ext ?_ ?_)
    (congrArg (· * A.theta) (map_intCast A.inclOdd.toAlgHom ε))
  · exact (mul_zero ((ε : ℤ) : A)).symm
  · change ((ε : ℤ) : A) = 0 * 0 + A.parity ((ε : ℤ) : A) * 1
    rw [map_intCast, mul_one, zero_mul, zero_add]

/-- Coordinates that agree up to a sign near a point are isometric there. -/
theorem isometricAt_of_eq_mul (p : Hom M S) {c c' : OddChart M} {W : Opens M.space}
    (h : W ≤ c.domain) (h' : W ≤ c'.domain) {y : M.space} (hy : y ∈ W) (ε : ℤˣ)
    (e : M.restrict h' c'.coord = ((ε : ℤ) : M.functions W) * M.restrict h c.coord) :
    c.IsometricAt p c' y := by
  refine ⟨⊤, signIsometry _ ε, W, h, h', le_top, hy, e.trans (Eq.symm ?_)⟩
  have h₀ : M.restrict le_top (p.pullback ⊤ 0) = (0 : M.functions W) :=
    (congrArg (M.restrict le_top) (map_zero (p.pullback ⊤).toAlgHom)).trans
      (map_zero (M.restrict le_top).toAlgHom)
  have h₁ : M.restrict le_top (p.pullback ⊤ ((ε : ℤ) : S.functions ⊤)) =
      ((ε : ℤ) : M.functions W) :=
    (congrArg (M.restrict le_top) (map_intCast (p.pullback ⊤).toAlgHom _)).trans
      (map_intCast (M.restrict le_top).toAlgHom _)
  exact (congrArg₂ (fun a b => a + b * _) h₀ h₁).trans (zero_add _)

/-- The action on `P × ℝ^{0|1}` for which an element `g` of the group multiplies `θ` by `χ g`. -/
def flatCovering : Covering (oddLine P) G X where
  proj := d.proj
  isOpenQuotientMap_proj := d.isOpenQuotientMap_proj
  act g := oddLineMap (d.act g) (signIsometry _ (χ g))
  act_one := by rw [d.act_one, map_one, signIsometry_one, oddLineMap_id]
  act_mul g h := by
    rw [oddLineMap_comp, signIsometry_map, ← signIsometry_mul, ← map_mul, ← d.act_mul]
  proj_eq_iff := d.proj_eq_iff
  exists_small := d.exists_small

/-- The quotient of `P × ℝ^{0|1}` by this action, with its projection to the quotient of `P`. -/
def flatProj : Hom (flatCovering d χ).quotient d.quotient :=
  (flatCovering d χ).desc (d.toQuotient.comp (oddLineProj P)) fun g => by
    refine (congrArg d.toQuotient.comp (oddLineProj_comp_map _ _)).trans ?_
    exact congrArg (Hom.comp · (oddLineProj P)) (d.toQuotient_comp_act g)

theorem isOpenEmbeddingOn_comp_incl {f : Hom M N} {U : Opens M.space} (h : f.IsOpenEmbeddingOn U) :
    (f.comp (M.incl U)).IsOpenEmbeddingOn ⊤ := by
  refine Hom.IsOpenEmbeddingOn.of_existsUnique h.1 fun T k hk => ?_
  obtain ⟨g, ⟨hg, rfl⟩, hu⟩ := h.2 T k fun t => by
    obtain ⟨x, hx⟩ := hk t
    exact ⟨x.1, x.2, hx⟩
  exact ⟨g.lift hg, congrArg f.comp (incl_comp_lift g hg), fun l hl => incl_comp_injective
    ((hu ((M.incl U).comp l) ⟨fun t => (l t).2, hl⟩).trans (incl_comp_lift g hg).symm)⟩

/-- The part of the quotient that is the image of a small open set. -/
def flatPart (B : Opens P.space) : Hom ((oddLine P).sub B) (flatCovering d χ).quotient :=
  (flatCovering d χ).toQuotient.comp ((oddLine P).incl B)

variable {d} in
theorem isOpenEmbeddingOn_flatPart {B : Opens P.space} (hB : d.IsSmall B) :
    (flatPart d χ B).IsOpenEmbeddingOn ⊤ :=
  isOpenEmbeddingOn_comp_incl ((flatCovering d χ).isOpenEmbeddingOn hB)

theorem flatProj_comp_toQuotient : (flatProj d χ).comp (flatCovering d χ).toQuotient =
    d.toQuotient.comp (oddLineProj P) :=
  (flatCovering d χ).desc_comp _ _

theorem bijective_flatProj : Function.Bijective (flatProj d χ).toContinuousMap := by
  have h (y : X) : (flatProj d χ).toContinuousMap y = y := by
    obtain ⟨x, rfl⟩ := d.surjective_proj y
    exact congrArg (fun k : Hom (oddLine P) d.quotient => k.toContinuousMap x)
      (flatProj_comp_toQuotient d χ)
  exact ⟨fun x y e => (h x).symm.trans (e.trans (h y)), fun y => ⟨y, h y⟩⟩

theorem flatProj_comp_flatPart (B : Opens P.space) : (flatProj d χ).comp (flatPart d χ B) =
    (d.toQuotient.comp (oddLineProj P)).comp ((oddLine P).incl B) :=
  congrArg (Hom.comp · ((oddLine P).incl B)) (flatProj_comp_toQuotient d χ)

/-- The quotient of `P × ℝ^{0|1}` by a group that acts on `P` and changes the sign of `θ` through a
character `χ`. -/
def flat : OddFamily d.quotient where
  total := (flatCovering d χ).quotient
  proj := flatProj d χ
  atlas := {c | ∃ B : Opens P.space, d.IsSmall B ∧ (c.domain : Set _) ⊆ range (flatPart d χ B) ∧
    c.pullback (flatPart d χ B) = (thetaChart B).pullback ((oddLine P).incl B)}
  isOpenEmbedding := by
    rintro c ⟨B, hB, hc, e⟩
    refine OddChart.isOpenEmbedding_of_pullback (isOpenEmbeddingOn_flatPart χ hB) hc ?_
    rw [e, flatProj_comp_flatPart]
    exact isOpenEmbedding_sub (isOpenEmbedding_thetaChart (d.isOpenEmbeddingOn hB)) B
  exists_chart y := by
    obtain ⟨x, rfl⟩ := d.surjective_proj y
    obtain ⟨B, hx, hB⟩ := d.exists_small x
    obtain ⟨c, hc, e⟩ := OddChart.exists_pullback_eq (isOpenEmbeddingOn_flatPart χ (B := B) hB)
      ((thetaChart B).pullback ((oddLine P).incl B))
    refine ⟨c, ⟨B, hB, hc, e⟩, ?_⟩
    have h : (⟨x, hx⟩ : B) ∈ (c.pullback (flatPart d χ B)).domain := e ▸ hx
    exact h
  isometricAt := by
    rintro c ⟨B, hB, hc, e⟩ c' ⟨B', hB', hc', e'⟩ y hy hy'
    obtain ⟨x, rfl⟩ := hc hy
    obtain ⟨x', hx'⟩ := hc' hy'
    obtain ⟨g, hg⟩ := (d.proj_eq_iff x.1 x'.1).1 hx'.symm
    let D : Opens P.space := B ⊓ Opens.comap (d.act g).toContinuousMap B'
    have hD : d.IsSmall D := hB.mono inf_le_left
    let i := (oddLine P).incl D
    let j := (oddLine P).inclusion (inf_le_left : D ≤ B)
    let k := (((flatCovering d χ).act g).comp i).lift (U := B') fun z => z.2.2
    have hj : (flatPart d χ B).comp j = flatPart d χ D :=
      congrArg (flatCovering d χ).toQuotient.comp
        (incl_comp_inclusion (M := oddLine P) (inf_le_left : D ≤ B))
    have hk : (flatPart d χ B').comp k = flatPart d χ D := by
      have h := congrArg (fun f : Hom (oddLine P) _ => f.comp i)
        ((flatCovering d χ).toQuotient_comp_act g)
      exact (congrArg (flatCovering d χ).toQuotient.comp
        (incl_comp_lift (((flatCovering d χ).act g).comp i) fun z => z.2.2)).trans h
    refine OddChart.isometricAt_of_pullback (isOpenEmbeddingOn_flatPart χ hD)
      (x := ⟨x.1, x.2, show d.act g x.1 ∈ B' from hg ▸ x'.2⟩) ?_
    have h₁ : c.pullback (flatPart d χ D) = (thetaChart B).pullback i := by
      rw [← hj]
      refine (congrArg (OddChart.pullback · j) e).trans ?_
      exact (pullback_pullback _ _ _).trans (congrArg (thetaChart B).pullback
        (incl_comp_inclusion (M := oddLine P) (inf_le_left : D ≤ B)))
    have h₂ : c'.pullback (flatPart d χ D) =
        (thetaChart B').pullback (((flatCovering d χ).act g).comp i) := by
      rw [← hk]
      refine (congrArg (OddChart.pullback · k) e').trans ?_
      exact (pullback_pullback _ _ _).trans (congrArg (thetaChart B').pullback
        (incl_comp_lift (((flatCovering d χ).act g).comp i) fun z => z.2.2))
    rw [h₁, h₂]
    refine isometricAt_of_eq_mul _ (W := (⊤ : Opens D)) (fun (z : D) _ => z.2.1)
      (fun (z : D) _ => z.2.2) (Opens.mem_top (α := D) _) (χ g) ?_
    have hθ {U : Opens P.space} (hU : (⊤ : Opens D) ≤ Opens.comap i.toContinuousMap U) :
        ((oddLine P).sub D).restrict hU (i.pullback U (oddTheta U)) = oddTheta (subImage ⊤) :=
      ((oddLine P).restrict_restrict _ _ _).trans (restrict_oddTheta _)
    refine (congrArg (fun a => ((oddLine P).sub D).restrict _ (i.pullback _ a))
      (oddLineMap_pullback_theta (d.act g) (χ g) B')).trans ?_
    refine (congrArg (((oddLine P).sub D).restrict _)
      (map_mul (i.pullback _).toAlgHom _ _)).trans ?_
    refine (map_mul (((oddLine P).sub D).restrict _).toAlgHom _ _).trans ?_
    refine congrArg₂ (· * ·) ?_ ((hθ _).trans (hθ _).symm)
    exact (congrArg (((oddLine P).sub D).restrict _) (map_intCast (i.pullback _).toAlgHom _)).trans
      (map_intCast (((oddLine P).sub D).restrict _).toAlgHom _)

/-- The projection to the quotient. -/
def toFlat : OddFamily.Isometry d.toQuotient (OddFamily.line P) (flat d χ) where
  map := (flatCovering d χ).toQuotient
  proj_comp := flatProj_comp_toQuotient d χ
  isometricAt := by
    rintro _ rfl c hc y - hy
    obtain ⟨B, hyB, hB⟩ := d.exists_small y
    obtain ⟨c', hc', e⟩ := OddChart.exists_pullback_eq (isOpenEmbeddingOn_flatPart χ (B := B) hB)
      ((thetaChart B).pullback ((oddLine P).incl B))
    have hyc : (⟨y, hyB⟩ : B) ∈ (c'.pullback (flatPart d χ B)).domain := e ▸ hyB
    refine .trans ?_ (((flat d χ).isometricAt c' ⟨B, hB, hc', e⟩ c hc _ hyc hy).map
      (flatProj_comp_toQuotient d χ))
    refine OddChart.isometricAt_of_pullback (a := (oddLine P).incl B) (x := ⟨y, hyB⟩)
      (isOpenEmbeddingOn_comp_incl (isOpenEmbeddingOn_id (M := oddLine P) B)) ?_
    refine Eq.subst (motive := fun k => OddChart.IsometricAt _ _ k _) e.symm ?_
    exact OddChart.IsometricAt.map (φ := (oddLine P).incl B) (f := .id P) rfl
      (isometricAt_thetaChart (oddLineProj P) (U := ⊤) trivial hyB)

/-- If an element of the group changes the sign of `θ`, there is no isometry from the quotient to a
product. -/
theorem isEmpty_isometry_flat [ConnectedSpace P.space] {h : G} (hχ : χ h = -1) :
    IsEmpty (OddFamily.Isometry (.id _) (flat d χ) (.line _)) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨g, hg⟩ := OddFamily.exists_eq_lineIsometry (φ.comp (toFlat d χ))
  have hm : φ.map.comp (flatCovering d χ).toQuotient = oddLineMap d.toQuotient g :=
    congrArg OddFamily.Isometry.map hg
  have hs : g.map (d.act h).onGlobal * signIsometry _ (χ h) = g := by
    refine (oddLineMap_injective (c := d.toQuotient.comp (d.act h)) (d := d.toQuotient) ?_).2
    rw [← oddLineMap_comp, ← hm]
    exact congrArg φ.map.comp ((flatCovering d χ).toQuotient_comp_act h)
  let F (x : P.space) : ℝ := P.evalAt (⟨x, trivial⟩ : (⊤ : Opens P.space)) g.sign
  have hF : Continuous F := (continuous_evalAt g.sign).comp (continuous_id.subtype_mk _)
  have hF₁ (x : P.space) : F x * F x = 1 := by
    rw [← map_mul, g.sign_mul_sign, map_one]
  have hF₂ (x : P.space) : F (d.act h x) = -F x := by
    have k := congrArg
      (fun g : OddIsometry _ => P.evalAt (⟨x, trivial⟩ : (⊤ : Opens P.space)) g.sign) hs
    rw [hχ] at k
    have k₁ : P.evalAt (⟨x, trivial⟩ : (⊤ : Opens P.space)) ((d.act h).onGlobal g.sign) =
        F (d.act h x) :=
      (evalAt_restrict _ _ _).trans (evalAt_pullback (d.act h) g.sign _)
    have k₂ : P.evalAt (⟨x, trivial⟩ : (⊤ : Opens P.space))
        (signIsometry (P.functions ⊤) (-1)).sign = -1 :=
      (map_intCast (P.evalAt _) _).trans (by norm_num)
    have k₃ := (map_mul (P.evalAt (⟨x, trivial⟩ : (⊤ : Opens P.space))) _ _).symm.trans k
    rw [← neg_eq_iff_eq_neg, ← mul_neg_one, ← k₁, ← k₂]
    exact k₃
  obtain ⟨x⟩ := ‹ConnectedSpace P.space›.toNonempty
  obtain ⟨y, hy⟩ : (0 : ℝ) ∈ range F := by
    rcases le_total (F x) 0 with hx | hx
    · exact mem_range_of_exists_le_of_exists_ge hF ⟨x, hx⟩ ⟨_, (hF₂ x).symm ▸ neg_nonneg.2 hx⟩
    · exact mem_range_of_exists_le_of_exists_ge hF ⟨_, (hF₂ x).symm ▸ neg_nonpos.2 hx⟩ ⟨x, hx⟩
  exact zero_ne_one ((mul_zero _).symm.trans (hy ▸ hF₁ y))

end Flat

end Checks

end
