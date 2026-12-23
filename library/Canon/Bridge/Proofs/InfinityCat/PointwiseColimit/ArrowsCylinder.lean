import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.Arrows
import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.Fibrewise
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitColumn

/-!
# The mapping cylinder of the arrows into a diagram

For `j : C ⟶ P` and `t : T ⟶ P` the mapping cylinder of the targets of the arrows from `j` to `t`
maps to `P`. If at every vertex of `T` the arrows into its value form a colimit cocone after
`F : P ⟶ D`, cocones under this map followed by `F` extend from the start of the mapping cylinder
to the whole: over a simplex of `T` everything deforms to the last vertex, where this is the
hypothesis.

## Main results

* `SSet.arrowsInto.cylinderMap`, `SSet.arrowsInto.mapCylinder`
* `SSet.arrowsInto.extendsCocones_range_start`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet

namespace arrowsInto

/-- The contraction of a standard simplex onto its last vertex. -/
def contractToLast (d : ℕ) : (Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[d] where
  app l := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ if stdSimplex.asOrderHom x.2 k = 0 then stdSimplex.asOrderHom x.1 k else Fin.last d,
      fun a b hab ↦ by
        have h₂ := (stdSimplex.asOrderHom x.2).monotone hab
        have h₁ := (stdSimplex.asOrderHom x.1).monotone hab
        dsimp only
        split_ifs with ha hb hb
        · exact h₁
        · exact Fin.le_last _
        · exact absurd (le_antisymm (h₂.trans_eq hb) (Fin.zero_le _)) ha
        · exact le_rfl⟩)
  naturality _ _ _ := rfl

theorem ι₀_contractToLast (d : ℕ) : ι₀ ≫ contractToLast.{u} d = 𝟙 _ := by
  apply SSet.hom_ext; intro l; ext x; apply stdSimplex.objEquiv.injective; ext k; rfl

/-- The contraction keeps the last vertex and at time `1` takes everything there. -/
theorem contractToLast_app_eq_last {d : ℕ} {m : SimplexCategoryᵒᵖ} (y : (Δ[d] : SSet.{u}).obj m)
    (e : (Δ[1] : SSet.{u}).obj m) (i : Fin (m.unop.len + 1))
    (h : stdSimplex.asOrderHom y i = Fin.last d ∨ stdSimplex.asOrderHom e i = 1) :
    stdSimplex.asOrderHom ((contractToLast d).app m (y, e)) i = Fin.last d := by
  change (if stdSimplex.asOrderHom e i = 0 then stdSimplex.asOrderHom y i else Fin.last d) = _
  rcases h with h | h <;> simp [h]

/-- The last vertex of a simplex. -/
def lastVertexPart (d : ℕ) : (Δ[d] : SSet.{u}).Subcomplex where
  obj _ := {y | ∀ i, stdSimplex.asOrderHom y i = Fin.last d}
  map f _ hy i := hy (f.unop.toOrderHom i)

/-- The inclusion of the last vertex of a simplex. -/
abbrev lastVertexIncl (d : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[d] :=
  const (stdSimplex.obj₀Equiv.symm (Fin.last d))

theorem eq_lastVertexIncl_app {d : ℕ} {m : SimplexCategoryᵒᵖ} {y : (Δ[d] : SSet.{u}).obj m}
    (hy : y ∈ (lastVertexPart d).obj m) (q : (Δ[0] : SSet.{u}).obj m) :
    (lastVertexIncl d).app m q = y := by
  refine stdSimplex.objEquiv.injective ?_
  ext i
  exact congrArg Fin.val (hy i).symm

/-- Every time in the horn of the interval at its end is the end. -/
theorem eq_one_of_mem_horn_last_one {m : SimplexCategoryᵒᵖ} {e : (Δ[1] : SSet.{u}).obj m}
    (he : e ∈ (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).obj m)
    (i : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom e i = 1 := by
  obtain rfl : e = stdSimplex.const 1 1 m :=
    Canon.RelativeExtension.eq_of_mem_horn_last he
  rfl

end arrowsInto

variable {C P D T T' : SSet.{u}}

private theorem comp_lift_toPt {A B : SSet.{u}} (g : A ⟶ B) :
    g ≫ lift (𝟙 B) (toPt_o B) = lift (𝟙 A) (toPt_o A) ≫ g ▷ (Δ[0] : SSet.{u}) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

namespace arrowsInto

open mappingCylinder_o (start top body)

variable (j : C ⟶ P) (t : T ⟶ P)

/-- The map out of the mapping cylinder of the targets of the arrows. -/
def cylinderMap : (mappingCylinder_o (tgt j t) : SSet.{u}) ⟶ P :=
  lift (𝟙 _) (toPt_o _) ≫ mappingCylinder_o.desc (fst _ _ ≫ cyl j t) (fst _ _ ≫ t) (by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ι₁_cyl,
      CartesianMonoidalCategory.whiskerRight_fst_assoc])

theorem body_cylinderMap : body (tgt j t) ≫ cylinderMap j t = cyl j t := by
  rw [cylinderMap, ← Category.assoc, comp_lift_toPt, Category.assoc, mappingCylinder_o.body_desc,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

theorem top_cylinderMap : top (tgt j t) ≫ cylinderMap j t = t := by
  rw [cylinderMap, ← Category.assoc, comp_lift_toPt, Category.assoc, mappingCylinder_o.top_desc,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

theorem start_cylinderMap : start (tgt j t) ≫ cylinderMap j t = src j t ≫ j := by
  rw [mappingCylinder_o.start_eq, Category.assoc, body_cylinderMap, ι₀_cyl]

variable {j t} {t' : T' ⟶ P} (f : T' ⟶ T) (hf : f ≫ t = t')

/-- The map of mapping cylinders given by a map of diagrams. -/
def mapCylinder :
    (mappingCylinder_o (tgt j t') : SSet.{u}) ⟶ (mappingCylinder_o (tgt j t) : SSet.{u}) :=
  Subcomplex.lift (lift ((mappingCylinder_o (tgt j t')).ι ≫ fst _ _ ≫ cone.map (reindex f hf))
    ((mappingCylinder_o (tgt j t')).ι ≫ snd _ _ ≫ f)) (by
    rintro m - ⟨⟨p, hp⟩, rfl⟩ h
    exact congrArg (f.app m) (hp h))

theorem start_mapCylinder :
    start (tgt j t') ≫ mapCylinder f hf = reindex f hf ≫ start (tgt j t) := rfl

theorem top_mapCylinder : top (tgt j t') ≫ mapCylinder f hf = f ≫ top (tgt j t) :=
  (cancel_mono (mappingCylinder_o (tgt j t)).ι).1 (CartesianMonoidalCategory.hom_ext _ _
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
      refine (cone.eq_tip_of_mem fun _ ↦ rfl).trans ?_
      symm
      refine (cone.eq_tip_of_mem fun _ ↦ rfl).trans ?_
      rfl) (Eq.trans (b := f) rfl rfl))

theorem body_mapCylinder :
    body (tgt j t') ≫ mapCylinder f hf = reindex f hf ▷ Δ[1] ≫ body (tgt j t) := rfl

theorem mapCylinder_cylinderMap : mapCylinder f hf ≫ cylinderMap j t = cylinderMap j t' := by
  classical
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨c, b⟩, hc⟩ ↦ ?_
  change (if h : stdSimplex.asOrderHom (ConeSimplex.height c) 0 = 0 then
      (cyl j t).app m ((reindex f hf).app m (ConeSimplex.below c h), ConeSimplex.height c)
      else t.app m (f.app m b)) =
    if h : stdSimplex.asOrderHom (ConeSimplex.height c) 0 = 0 then
      (cyl j t').app m (ConeSimplex.below c h, ConeSimplex.height c) else t'.app m b
  by_cases h : stdSimplex.asOrderHom (ConeSimplex.height c) 0 = 0
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf m) b

theorem reindex_injective_of_snd {m : SimplexCategoryᵒᵖ}
    {z z' : (arrowsInto j t' : SSet.{u}).obj m}
    (h : (reindex f hf).app m z = (reindex f hf).app m z')
    (h' : z.1.2 = z'.1.2) : z = z' :=
  Subtype.ext (Prod.ext (congrArg Prod.fst (congrArg Subtype.val h) :) h')

variable (j) (F : P ⟶ D) [Quasicategory P] [Quasicategory D]

/-- Over a simplex cocones extend from the start of the mapping cylinder if the arrows into the
value at the last vertex form a colimit cocone. -/
theorem extendsCocones_range_start_simplex {d : ℕ} (τ : (Δ[d] : SSet.{u}) ⟶ P)
    (hF : IsColimitCylinder
      (cyl j (const (τ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last d))) : (Δ[0] : SSet.{u}) ⟶ P) ≫
        F) (F.app _ (τ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last d))))) :
    ExtendsCocones (Subcomplex.range (start (tgt j τ))) (cylinderMap j τ ≫ F) := by
  let φ := tgt j τ
  let M : ((cone (arrowsInto j τ : SSet.{u})) ⊗ Δ[d]).Subcomplex := mappingCylinder_o φ
  let ω : (M : SSet.{u}) ⟶ Δ[d] := M.ι ≫ snd _ _
  let G : (M : SSet.{u}) ⟶ D := cylinderMap j τ ≫ F
  let V : (M : SSet.{u}).Subcomplex := (lastVertexPart d).preimage ω
  let L : (M : SSet.{u}).Subcomplex := Subcomplex.range (start φ)
  let U : (M : SSet.{u}).Subcomplex := Subcomplex.range (top φ)
  let p₀ : (M : SSet.{u}).Subcomplex := U ⊓ V
  -- cocones extend from the last point of the end
  have hU : ExtendsCocones (p₀.preimage U.ι) (U.ι ≫ G) := by
    refine ExtendsCocones.of_deformation (Subcomplex.lift
      ((U.ι ≫ ω) ▷ Δ[1] ≫ contractToLast d ≫ top φ)
      (by rintro m - ⟨z, rfl⟩; exact ⟨_, rfl⟩)) ?_ ?_ _
    · rw [← cancel_mono U.ι]
      show ι₀ ≫ (U.ι ≫ ω) ▷ Δ[1] ≫ contractToLast d ≫ top φ = 𝟙 _ ≫ U.ι
      rw [ι₀_comp_assoc, reassoc_of% ι₀_contractToLast, Category.id_comp]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, b, hb⟩ ↦ ?_
      subst hb
      rfl
    · rintro m ⟨⟨x, hx⟩, e⟩ hz
      refine ⟨⟨_, rfl⟩, fun i ↦ contractToLast_app_eq_last _ _ _ ?_⟩
      rcases hz with ⟨-, he⟩ | ⟨hx', -⟩
      exacts [Or.inr (eq_one_of_mem_horn_last_one he i), Or.inl (hx'.2 i)]
  have hpM : ExtendsCocones p₀ G := ExtendsCocones.trans inf_le_left hU
    (ExtendsCocones.of_deformation (mappingCylinder_o.push φ) (mappingCylinder_o.ι₀_push φ)
      (mappingCylinder_o.unionProd_le_preimage_push φ) G)
  -- the part over the last vertex deforms onto that point
  have hpV : ExtendsCocones (p₀.preimage V.ι) (V.ι ≫ G) := by
    refine ExtendsCocones.of_deformation (Subcomplex.lift (V.ι ▷ Δ[1] ≫ mappingCylinder_o.push φ)
      (by rintro m - ⟨⟨x, e⟩, rfl⟩; exact x.2)) ?_ ?_ _
    · rw [← cancel_mono V.ι]
      show ι₀ ≫ V.ι ▷ Δ[1] ≫ mappingCylinder_o.push φ = 𝟙 _ ≫ V.ι
      rw [ι₀_comp_assoc, mappingCylinder_o.ι₀_push, Category.comp_id, Category.id_comp]
    · rintro m ⟨⟨x, hx⟩, e⟩ hz
      refine ⟨mappingCylinder_o.unionProd_le_preimage_push φ m (?_ :
        ((x, e) : ((M : SSet.{u}) ⊗ Δ[1]).obj m) ∈ _), hx⟩
      rcases hz with ⟨-, he⟩ | ⟨hx', -⟩
      exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hx'.1, trivial⟩]
  have hVM : ExtendsCocones V G := hpM.of_le inf_le_right hpV
  -- over the last vertex this is the hypothesis
  have hLV : ExtendsCocones ((L ⊓ V).preimage V.ι) (V.ι ≫ G) := by
    let x := τ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last d))
    let u₀ : (Δ[0] : SSet.{u}) ⟶ P := const x
    have hu : lastVertexIncl d ≫ τ = u₀ := const_comp _ _
    let r := reindex (j := j) (lastVertexIncl d) hu
    let N : SSet.{u} := arrowsInto j u₀
    let i : cone N ⟶ (V : SSet.{u}) := Subcomplex.lift
      (Subcomplex.lift (lift (cone.map r) (const (stdSimplex.obj₀Equiv.symm (Fin.last d))))
        (by
          rintro m - ⟨c, rfl⟩ h
          exact stdSimplex.objEquiv.injective (by ext k; rfl)))
      (by rintro m - ⟨c, rfl⟩ k; rfl)
    have hri : ∀ m, Function.Injective (r.app m) := fun m z z' h ↦
      reindex_injective_of_snd _ hu h (eq_of_stdSimplex_zero _ _)
    have : Mono i := by
      have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun c c' h ↦
        cone.map_injective (hri m)
          (congrArg Prod.fst (congrArg Subtype.val (congrArg Subtype.val h)) :)
      exact NatTrans.mono_of_mono_app _
    intro W
    refine ExtendsCocones.of_mono_cover (i := i) (fun {m} y ↦ Or.inr ?_) ?_
    · obtain ⟨⟨⟨c, b⟩, hc⟩, hb⟩ := y
      let q : (Δ[0] : SSet.{u}).obj m := (toPt_o (Δ[d] : SSet.{u})).app m b
      have hq : (lastVertexIncl d).app m q = b := eq_lastVertexIncl_app hb q
      let c' : ConeSimplex N m := ⟨ConeSimplex.height c, fun h ↦
        ⟨((ConeSimplex.below c h).1.1, q), by
          have e := (ConeSimplex.below c h).2
          show _ = u₀.app m q
          rw [← hu]
          show _ = τ.app m ((lastVertexIncl d).app m q)
          have e₂ : (ConeSimplex.below c h).1.2 = b := hc h
          rw [hq, ← e₂]
          exact e⟩⟩
      refine ⟨c', Subtype.ext (Subtype.ext (Prod.ext (ConeSimplex.eq_of rfl fun h _ ↦
        Subtype.ext (Prod.ext rfl ?_)) ?_))⟩
      · exact hq.trans (hc h).symm
      · exact hq
    · have hA : ((L ⊓ V).preimage V.ι).preimage i = Subcomplex.range (cone.base N) := by
        ext m c
        refine ⟨fun h ↦ cone.mem_range_base.2 ((mappingCylinder_o.mem_range_start φ).1 h.1),
          fun h ↦ ⟨(mappingCylinder_o.mem_range_start φ).2
            ((cone.mem_range_base (x := c)).1 h), fun _ ↦ rfl⟩⟩
      rw [hA]
      intro W₁ W₁' a k k₀ k₁
      have hb : cone.body N ≫ i ≫ V.ι ≫ G = cyl j u₀ ≫ F := by
        have : cone.body N ≫ i ≫ V.ι = body (tgt j u₀) ≫ mapCylinder (lastVertexIncl d) hu := rfl
        rw [reassoc_of% this]
        simp only [G, ← Category.assoc (mapCylinder _ _) (cylinderMap j τ),
          mapCylinder_cylinderMap]
        rw [← Category.assoc, body_cylinderMap]
      have e : (i ≫ V.ι).app _ (cone.tip N) =
          (top φ).app _ (stdSimplex.obj₀Equiv.symm (Fin.last d)) := by
        refine Subtype.ext (Prod.ext (cone.eq_tip_of_mem fun _ ↦ rfl) ?_)
        exact stdSimplex.objEquiv.injective (by ext k; rfl)
      have htip : (i ≫ V.ι ≫ G).app _ (cone.tip N) = F.app _ x := by
        rw [← Category.assoc i V.ι G, NatTrans.comp_app, ConcreteCategory.comp_apply, e]
        show (top φ ≫ cylinderMap j τ ≫ F).app _ (stdSimplex.obj₀Equiv.symm (Fin.last d)) = _
        rw [← Category.assoc, top_cylinderMap]
        rfl
      have := cone.rlp_reindex_base (i ≫ V.ι ≫ G) (by rw [hb, htip]; exact hF) W₁'.ι
        (inferInstanceAs (Mono W₁'.ι))
      exact coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty _ _ W₁' a k k₀ k₁
  have hLVM : ExtendsCocones (L ⊓ V) G := ExtendsCocones.trans inf_le_right hLV hVM
  -- the start deforms into its part over the last vertex
  intro W
  refine hLVM.of_le inf_le_left ?_
  obtain ⟨H, H₀, -, Ht⟩ := exists_deformation (j := j) (t := τ) (contractToLast d)
    (ι₀_contractToLast d)
  intro W₂
  refine ExtendsCocones.of_mono_cover (i := Subfunctor.toRange (start φ)) (fun y ↦ Or.inr ?_) ?_
  · obtain ⟨_, a, rfl⟩ := y
    exact ⟨a, rfl⟩
  · refine ExtendsCocones.of_deformation H H₀ ?_ _
    rintro m ⟨a, e⟩ hz
    refine ⟨⟨_, rfl⟩, fun i ↦ ?_⟩
    show stdSimplex.asOrderHom ((tgt j τ).app m (H.app m (a, e))) i = _
    rw [show (tgt j τ).app m (H.app m (a, e)) = (contractToLast d).app m ((tgt j τ).app m a, e)
      from ConcreteCategory.congr_hom (NatTrans.congr_app Ht m)
        ((a, e) : ((arrowsInto j τ : SSet.{u}) ⊗ Δ[1]).obj m)]
    refine contractToLast_app_eq_last _ _ _ ?_
    rcases hz with ⟨-, he⟩ | ⟨ha, -⟩
    exacts [Or.inr (eq_one_of_mem_horn_last_one he i), Or.inl (ha.2 i)]

/-- Cocones extend from the start of the mapping cylinder if at every vertex the arrows into its
value form a colimit cocone. -/
theorem extendsCocones_range_start (t : T ⟶ P)
    (hF : ∀ x : T _⦋0⦌, IsColimitCylinder
      (cyl j (const (t.app _ x) : (Δ[0] : SSet.{u}) ⟶ P) ≫ F) (F.app _ (t.app _ x))) :
    ExtendsCocones (Subcomplex.range (start (tgt j t))) (cylinderMap j t ≫ F) := by
  refine ExtendsCocones.of_fibrewise ((mappingCylinder_o (tgt j t)).ι ≫ snd _ _) _ _ fun d σ ↦ ?_
  let ψ : (mappingCylinder_o (tgt j (σ ≫ t)) : SSet.{u}) ⟶
      (baseChange.complex ((mappingCylinder_o (tgt j t)).ι ≫ snd _ _) σ : SSet.{u}) :=
    Subcomplex.lift (lift ((mappingCylinder_o (tgt j (σ ≫ t))).ι ≫ snd _ _) (mapCylinder σ rfl))
      (by rintro m - ⟨z, rfl⟩; rfl)
  have : Mono ψ := by
    have : ∀ m, Mono (ψ.app m) := fun m ↦ (mono_iff_injective _).2 fun z z' h ↦ by
      have hb : z.1.2 = z'.1.2 := congrArg Prod.fst (congrArg Subtype.val h)
      have hc := congrArg Prod.fst (congrArg Subtype.val
        (congrArg Prod.snd (congrArg Subtype.val h)))
      obtain ⟨⟨⟨e, b⟩, y⟩, hz⟩ := z
      obtain ⟨⟨⟨e', b'⟩, y'⟩, hz'⟩ := z'
      obtain rfl : e = e' := congrArg ConeSimplex.height hc
      obtain rfl : y = y' := hb
      refine Subtype.ext (Prod.ext (ConeSimplex.eq_of rfl fun h _ ↦ ?_) rfl)
      have key : ∀ {u v : ConeSimplex (arrowsInto j t : SSet.{u}) m}, u = v →
          ∀ hu hv, u.below hu = v.below hv := by
        rintro u _ rfl _ _; rfl
      exact reindex_injective_of_snd σ rfl (key hc h h) ((hz h).trans (hz' h).symm)
    exact NatTrans.mono_of_mono_app _
  intro W
  refine ExtendsCocones.of_mono_cover (i := ψ) (fun {m} z ↦ Or.inr ?_) ?_
  · obtain ⟨⟨y, ⟨⟨c, b⟩, hc⟩⟩, hy⟩ := z
    let c' : ConeSimplex (arrowsInto j (σ ≫ t) : SSet.{u}) m := ⟨ConeSimplex.height c, fun h ↦
      ⟨((ConeSimplex.below c h).1.1, y), by
        show _ = t.app m (σ.app m y)
        have e₁ : σ.app m y = b := hy
        have e₂ : (ConeSimplex.below c h).1.2 = b := hc h
        rw [e₁, ← e₂]
        exact (ConeSimplex.below c h).2⟩⟩
    refine ⟨⟨(c', y), fun _ ↦ rfl⟩, Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
      (ConeSimplex.eq_of rfl fun h _ ↦ Subtype.ext (Prod.ext rfl ?_)) hy)))⟩
    exact hy.trans (hc h).symm
  · have hA : ((Subcomplex.range (start (tgt j t))).preimage
        ((baseChange.complex ((mappingCylinder_o (tgt j t)).ι ≫ snd _ _) σ).ι ≫ snd _ _)).preimage
          ψ = Subcomplex.range (start (tgt j (σ ≫ t))) := by
      ext m z
      exact ⟨fun h ↦ (mappingCylinder_o.mem_range_start _ (p := z)).2
          ((mappingCylinder_o.mem_range_start (tgt j t)).1 h),
        fun h ↦ (mappingCylinder_o.mem_range_start (tgt j t)).2
          ((mappingCylinder_o.mem_range_start _ (p := z)).1 h)⟩
    have hG : ψ ≫ (baseChange.complex ((mappingCylinder_o (tgt j t)).ι ≫ snd _ _) σ).ι ≫ snd _ _ ≫
        cylinderMap j t ≫ F = cylinderMap j (σ ≫ t) ≫ F := by
      show mapCylinder σ rfl ≫ cylinderMap j t ≫ F = _
      rw [← Category.assoc, mapCylinder_cylinderMap]
    rw [hA, hG]
    intro W₂
    exact extendsCocones_range_start_simplex j F (σ ≫ t)
      (hF (σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last d))))

end arrowsInto

end SSet
