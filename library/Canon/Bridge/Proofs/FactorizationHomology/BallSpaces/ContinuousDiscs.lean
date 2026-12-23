import Canon.Bridge.Proofs.FactorizationHomology.BallSpaces.ContinuousDisc
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluedKan

/-!
# Spaces of continuous families of discs in open subsets

Continuous families of framed discs in the members of a tuple of open subsets, and the inclusion
of the families smooth along fibres among them. Both form Kan complexes.

## Main definitions

* `Canon.ContinuousDiscs M X U l`: families over the `l`-simplex;
* `Canon.ContinuousDiscs.space`: their simplicial set over maps with a property;
* `Canon.DiscsInOpens.space`, `Canon.DiscsInOpens.toContinuousMap`: the families smooth along
  fibres and their inclusion.
-/

noncomputable section

open CategoryTheory Opposite Set Metric Simplicial

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

namespace ContinuousDisc

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- Families with the same values are equal. -/
theorem ext_apply {F G : ContinuousDisc M P} (h₁ : ∀ x s, F.toFun (x, s) = G.toFun (x, s))
    (h₂ : ∀ x s t, F.homotopy ((x, s), t) = G.homotopy ((x, s), t)) : F = G :=
  ContinuousDisc.ext (ContinuousMap.ext fun q ↦ h₁ q.1 q.2)
    (ContinuousMap.ext fun q ↦ h₂ q.1.1 q.1.2 q.2)

/-- Families given on the sets of a finite closed cover of the parameters, which agree on
overlaps, glue; smooth ones to a smooth one. -/
theorem exists_glue {ι : Type*} [Finite ι] {C : ι → Set Q} (hC : ∀ j, IsClosed (C j))
    (hcov : ∀ x, ∃ j, x ∈ C j) (r : ∀ j, C(C j, P)) (σ : ι → ContinuousDisc M P)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).comap (.const PUnit.{1} (r j ⟨x, h⟩)) = (σ j').comap (.const _ (r j' ⟨x, h'⟩))) :
    ∃ τ : ContinuousDisc M Q,
      (∀ j (x : C j), τ.comap (.const PUnit.{1} x.1) = (σ j).comap (.const _ (r j x))) ∧
        ((∀ j, (σ j).IsSmooth) → τ.IsSmooth) := by
  choose sel hsel using hcov
  let u : Q → P := fun x ↦ r (sel x) ⟨x, hsel x⟩
  have hfun : ∀ j (x : C j) y, (σ (sel x.1)).toFun (y, u x.1) = (σ j).toFun (y, r j x) :=
    fun j x y ↦ congrArg (fun d : ContinuousDisc M PUnit.{1} ↦ d.toFun (y, PUnit.unit))
      (hagree (sel x.1) j x.1 (hsel x.1) x.2)
  have hhom : ∀ j (x : C j) y t,
      (σ (sel x.1)).homotopy ((y, u x.1), t) = (σ j).homotopy ((y, r j x), t) :=
    fun j x y t ↦ congrArg
      (fun d : ContinuousDisc M PUnit.{1} ↦ d.homotopy ((y, PUnit.unit), t))
      (hagree (sel x.1) j x.1 (hsel x.1) x.2)
  have hcF : Continuous fun p : Q × Disc n ↦ (σ (sel p.1)).toFun (p.2, u p.1) :=
    continuous_glue hC (fun x ↦ ⟨sel x, hsel x⟩)
      (fun j ↦ (σ j).toFun.comp ⟨fun p ↦ (p.2, r j p.1), by fun_prop⟩) fun j x y ↦ hfun j x y
  have hcH : Continuous fun p : Q × (Disc n × unitInterval) ↦
      (σ (sel p.1)).homotopy ((p.2.1, u p.1), p.2.2) :=
    continuous_glue hC (fun x ↦ ⟨sel x, hsel x⟩)
      (fun j ↦ (σ j).homotopy.comp ⟨fun p ↦ ((p.2.1, r j p.1), p.2.2), by fun_prop⟩)
      fun j x z ↦ hhom j x z.1 z.2
  let τ : ContinuousDisc M Q :=
    { toFun := ⟨fun q ↦ (σ (sel q.2)).toFun (q.1, u q.2), hcF.comp continuous_swap⟩
      homotopy := ⟨fun q ↦ (σ (sel q.1.2)).homotopy ((q.1.1, u q.1.2), q.2),
        hcH.comp (f := fun q : (Disc n × Q) × unitInterval ↦ (q.1.2, (q.1.1, q.2))) (by fun_prop)⟩
      smooth := fun s ↦ (σ (sel s)).smooth (u s)
      injective := fun s ↦ (σ (sel s)).injective (u s)
      det_ne_zero := fun q ↦ (σ (sel q.1.2)).det_ne_zero _
      homotopy_zero := fun p ↦ (σ (sel p.2)).homotopy_zero _
      homotopy_one := fun x s a ↦ (σ (sel s)).homotopy_one x (u s) a }
  refine ⟨τ, fun j x ↦ ext_apply (fun y _ ↦ hfun j x y) fun y _ t ↦ hhom j x y t, fun hσ ↦ ?_⟩
  refine .of_closedCover isOpen_ball hC (fun t _ ↦ ⟨sel t, hsel t⟩)
    (g := fun j q ↦ (σ j).extend (q.1, r j q.2))
    (fun j ↦ ((hσ j).pullback (r j).continuous).mono fun q hq ↦ ⟨hq.1, mem_univ _⟩)
    fun j t _ e he ↦ ?_
  exact (τ.extend_coe ⟨e, he⟩ _).trans
    ((congrArg Subtype.val (hfun j t ⟨e, he⟩)).trans ((σ j).extend_coe ⟨e, he⟩ _).symm)

/-- A family of single framed embeddings as a continuous family. -/
def ofFamily {l : ℕ} (j : FramedEmbeddingFamily M 1 l) :
    ContinuousDisc M (TopologicalSimplex l) where
  toFun := ⟨fun q ↦ j.toFun (0 : Fin 1) q.1 q.2, j.continuous_toFun 0⟩
  homotopy := j.homotopy.comp ⟨fun q ↦ ((((0 : Fin 1), q.1.1), q.1.2), q.2), by fun_prop⟩
  smooth s z hz := ((j.smooth 0).1 (z, s) ⟨hz, mem_univ _⟩).contDiffWithinAt
  injective s x y h := congrArg Prod.snd (j.injective s (a₁ := ((0 : Fin 1), x))
    (a₂ := ((0 : Fin 1), y)) h)
  det_ne_zero _ := j.det_ne_zero _
  homotopy_zero _ := j.homotopy_zero _
  homotopy_one x s a := j.homotopy_one 0 x s a

theorem isSmooth_ofFamily {l : ℕ} (j : FramedEmbeddingFamily M 1 l) : (ofFamily j).IsSmooth :=
  j.smooth 0

/-- A family smooth along fibres as a family of single framed embeddings. -/
def toFamily {l : ℕ} (F : ContinuousDisc M (TopologicalSimplex l)) (h : F.IsSmooth) :
    FramedEmbeddingFamily M 1 l where
  toFun _ x s := F.toFun (x, s)
  homotopy := F.homotopy.comp ⟨fun q ↦ ((q.1.1.2, q.1.2), q.2), by fun_prop⟩
  smooth _ := h
  injective s p q e := Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (F.injective s e)
  det_ne_zero _ := F.det_ne_zero _
  homotopy_zero _ := F.homotopy_zero _
  homotopy_one _ x s a := F.homotopy_one x s a

theorem toFamily_ofFamily {l : ℕ} (j : FramedEmbeddingFamily M 1 l) (h : (ofFamily j).IsSmooth) :
    (ofFamily j).toFamily h = j :=
  FramedEmbeddingFamily.ext (funext fun i ↦ by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)
    (ContinuousMap.ext fun ⟨⟨⟨i, x⟩, s⟩, t⟩ ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl)

end ContinuousDisc

/-- A continuous family over the `l`-simplex of framed discs in the members of a tuple of open
subsets, disjoint when they go to one member. -/
structure ContinuousDiscs (M : FramedSubmanifold n E) (X : SegalGamma)
    (U : OpenTuple M.carrier) (l : ℕ) where
  /-- The map of finite pointed sets. -/
  map : X ⟶ U.index
  /-- The discs which have a target. -/
  disc : ∀ i, map.toFun i ≠ none → ContinuousDisc M (TopologicalSimplex l)
  inside : ∀ i (h : map.toFun i ≠ none) j, map.toFun i = some j →
    ∀ x s, (disc i h).toFun (x, s) ∈ U.member j
  disjoint : ∀ i i' (h : map.toFun i ≠ none) (h' : map.toFun i' ≠ none), i ≠ i' →
    map.toFun i = map.toFun i' → ∀ x y s, (disc i h).toFun (x, s) ≠ (disc i' h').toFun (y, s)

namespace ContinuousDiscs

variable {X : SegalGamma} {U : OpenTuple M.carrier} {l l' l'' : ℕ}

theorem ext {d d' : ContinuousDiscs M X U l} (h : d.map = d'.map)
    (hd : ∀ i h₁ h₂, d.disc i h₁ = d'.disc i h₂) : d = d' := by
  obtain ⟨m, e, _, _⟩ := d
  obtain ⟨m', e', _, _⟩ := d'
  obtain rfl : m = m' := h
  obtain rfl : e = e' := funext fun i ↦ funext fun hi ↦ hd i hi hi
  rfl

theorem disc_congr {d d' : ContinuousDiscs M X U l} (e : d = d') (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (h' : d'.map.toFun i ≠ none) : d.disc i h = d'.disc i h' := by
  subst e
  rfl

/-- The family pulled back along a continuous map of simplices. -/
def comap (d : ContinuousDiscs M X U l) (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    ContinuousDiscs M X U l' where
  map := d.map
  disc i h := (d.disc i h).comap u
  inside i h j hj x s := d.inside i h j hj x (u s)
  disjoint i i' h h' hne he x y s := d.disjoint i i' h h' hne he x y (u s)

theorem comap_comap (d : ContinuousDiscs M X U l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (v : C(TopologicalSimplex l'', TopologicalSimplex l')) :
    (d.comap u).comap v = d.comap (u.comp v) :=
  rfl

/-- Families with the same members are equal. -/
theorem eq_of_member {d d' : ContinuousDiscs M X U l}
    (h : ∀ s, d.comap (.const (TopologicalSimplex 0) s) = d'.comap (.const _ s)) : d = d' :=
  ext (congrArg (fun D : ContinuousDiscs M X U 0 ↦ D.map)
      (h (stdSimplex.vertex 0)) :) fun i h₁ h₂ ↦
    ContinuousDisc.ext_apply
      (fun x s ↦ congrArg (fun D : ContinuousDisc M _ ↦ D.toFun (x, stdSimplex.vertex 0))
        (disc_congr (h s) i h₁ h₂))
      fun x s t ↦ congrArg
        (fun D : ContinuousDisc M _ ↦ D.homotopy ((x, stdSimplex.vertex 0), t))
        (disc_congr (h s) i h₁ h₂)

/-- Families given on the sets of a closed cover of a simplex, with equal members on overlaps and
one map of pointed sets, glue; smooth ones to a smooth one. -/
theorem exists_glue {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l')}
    (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → ContinuousDiscs M X U l)
    (hmap : ∀ j j', (σ j).map = (σ j').map)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).comap (.const (TopologicalSimplex 0) (r j ⟨x, h⟩)) =
        (σ j').comap (.const _ (r j' ⟨x, h'⟩))) :
    ∃ τ : ContinuousDiscs M X U l',
      (∀ j (x : C j), τ.comap (.const (TopologicalSimplex 0) x.1) =
        (σ j).comap (.const _ (r j x))) ∧
      (∀ j, τ.map = (σ j).map) ∧
      ((∀ j i h, ((σ j).disc i h).IsSmooth) → ∀ i h, (τ.disc i h).IsSmooth) := by
  obtain ⟨j₀, -⟩ := hcov (stdSimplex.vertex 0)
  let o : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hne : ∀ j {i : Fin X.card}, (σ j₀).map.toFun i ≠ none → (σ j).map.toFun i ≠ none :=
    fun j i h ↦ by rwa [hmap j j₀]
  choose D hD hsmooth using fun (i : Fin X.card) (h : (σ j₀).map.toFun i ≠ none) ↦
    ContinuousDisc.exists_glue hC hcov r (fun j ↦ (σ j).disc i (hne j h)) fun j j' x hx hx' ↦
      congrArg (ContinuousDisc.comap · (.const PUnit.{1} o))
        (disc_congr (hagree j j' x hx hx') i (hne j h) (hne j' h))
  choose sel hsel using hcov
  have hfun : ∀ i h s y, (D i h).toFun (y, s) =
      ((σ (sel s)).disc i (hne _ h)).toFun (y, r (sel s) ⟨s, hsel s⟩) := fun i h s y ↦
    congrArg (fun d : ContinuousDisc M PUnit.{1} ↦ d.toFun (y, PUnit.unit))
      (hD i h (sel s) ⟨s, hsel s⟩)
  let τ : ContinuousDiscs M X U l' :=
    { map := (σ j₀).map
      disc := D
      inside := fun i h j hj x s ↦ by
        rw [hfun i h s x]
        exact (σ (sel s)).inside i _ j (by rw [hmap (sel s) j₀]; exact hj) x _
      disjoint := fun i i' h h' hne' he x y s ↦ by
        rw [hfun i h s x, hfun i' h' s y]
        exact (σ (sel s)).disjoint i i' _ _ hne' (by rw [hmap (sel s) j₀]; exact he) x y _ }
  refine ⟨τ, fun j x ↦ ext (hmap j₀ j) fun i h h' ↦ ContinuousDisc.ext_apply
    (fun y _ ↦ congrArg (fun d : ContinuousDisc M PUnit.{1} ↦ d.toFun (y, PUnit.unit))
      (hD i h j x))
    fun y _ t ↦ congrArg
      (fun d : ContinuousDisc M PUnit.{1} ↦ d.homotopy ((y, PUnit.unit), t)) (hD i h j x),
    fun j ↦ hmap j₀ j, fun hσ i h ↦ hsmooth i h fun j ↦ hσ j i _⟩

variable (M X U) (P : (X ⟶ U.index) → Prop)

/-- The space of continuous families of discs over maps of pointed sets with a property. -/
def space : SSet.{0} where
  obj L := {d : ContinuousDiscs M X U L.unop.len // P d.map}
  map u := ↾fun d ↦ ⟨d.1.comap (TopologicalSimplex.map u.unop), d.2⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (by
    change ContinuousDiscs.comap _ _ = _
    rw [unop_id, TopologicalSimplex.map_id]
    rfl)
  map_comp u v := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (by
    change ContinuousDiscs.comap _ _ = ContinuousDiscs.comap (ContinuousDiscs.comap _ _) _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl)

/-- Spaces of continuous families of discs are Kan complexes. -/
instance kanComplex_space : SSet.KanComplex (space M X U P) :=
  kanComplex_of_glue (fun d s ↦ ⟨d.1.comap (.const (TopologicalSimplex 0) s), d.2⟩)
    (fun g d _ ↦ Subtype.ext (comap_comap d.1 (TopologicalSimplex.map g) _))
    (fun h ↦ Subtype.ext (eq_of_member fun s ↦ congrArg Subtype.val (h s)))
    fun hC hcov r σ hcommon hagree ↦ by
      obtain ⟨j₀, -⟩ := hcov (stdSimplex.vertex 0)
      obtain ⟨τ, hτ, hτm, -⟩ := exists_glue hC hcov r (fun j ↦ (σ j).1)
        (fun j j' ↦ by
          obtain ⟨a, b, e⟩ := hcommon j j'
          exact congrArg (fun d ↦ d.1.map) e)
        fun j j' x h h' ↦ congrArg Subtype.val (hagree j j' x h h')
      exact ⟨⟨τ, (hτm j₀).symm ▸ (σ j₀).2⟩, fun j x ↦ Subtype.ext (hτ j x)⟩

end ContinuousDiscs

namespace DiscsInOpens

variable {X : SegalGamma} {U : OpenTuple M.carrier} {l : ℕ}

/-- A family smooth along fibres as a continuous family. -/
def toContinuous (d : DiscsInOpens M X U l) : ContinuousDiscs M X U l where
  map := d.map
  disc i h := ContinuousDisc.ofFamily (d.disc i h)
  inside i h j hj x s := d.inside i h j hj x s
  disjoint i i' h h' hne he x y s := d.disjoint i i' h h' hne he x y s

/-- A continuous family whose discs are smooth along fibres as a family smooth along fibres. -/
def ofContinuous (d : ContinuousDiscs M X U l) (hd : ∀ i h, (d.disc i h).IsSmooth) :
    DiscsInOpens M X U l where
  map := d.map
  disc i h := (d.disc i h).toFamily (hd i h)
  inside i h j hj x s := d.inside i h j hj x s
  disjoint i i' h h' hne he x y s := d.disjoint i i' h h' hne he x y s

theorem toContinuous_ofContinuous (d : ContinuousDiscs M X U l)
    (hd : ∀ i h, (d.disc i h).IsSmooth) : (ofContinuous d hd).toContinuous = d :=
  ContinuousDiscs.ext rfl fun _ _ _ ↦ ContinuousDisc.ext_apply (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

theorem toContinuous_injective :
    Function.Injective (toContinuous : DiscsInOpens M X U l → ContinuousDiscs M X U l) :=
  fun d d' e ↦ DiscsInOpens.ext (congrArg ContinuousDiscs.map e :) fun i h₁ h₂ ↦ by
    have h := ContinuousDiscs.disc_congr e i h₁ h₂
    rw [← ContinuousDisc.toFamily_ofFamily (d.disc i h₁) (ContinuousDisc.isSmooth_ofFamily _),
      ← ContinuousDisc.toFamily_ofFamily (d'.disc i h₂) (ContinuousDisc.isSmooth_ofFamily _)]
    exact FramedEmbeddingFamily.ext
      (funext fun _ ↦ funext fun x ↦ funext fun s ↦
        congrArg (fun D : ContinuousDisc M _ ↦ D.toFun (x, s)) h)
      (ContinuousMap.ext fun q ↦
        congrArg (fun D : ContinuousDisc M _ ↦ D.homotopy ((q.1.1.2, q.1.2), q.2)) h)

variable (M X U) (P : (X ⟶ U.index) → Prop)

/-- The space of families of discs in opens over maps of pointed sets with a property. -/
def space : SSet.{0} where
  obj L := {d : DiscsInOpens M X U L.unop.len // P d.map}
  map u := ↾fun d ↦ ⟨d.1.comap (TopologicalSimplex.map u.unop), d.2⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (by
    change DiscsInOpens.comap _ _ = _
    rw [unop_id, TopologicalSimplex.map_id]
    rfl)
  map_comp u v := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (by
    change DiscsInOpens.comap _ _ = DiscsInOpens.comap (DiscsInOpens.comap _ _) _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl)

/-- Spaces of families of discs in opens are Kan complexes. -/
instance kanComplex_space : SSet.KanComplex (space M X U P) :=
  kanComplex_of_glue (fun d s ↦ ⟨d.1.comap (.const (TopologicalSimplex 0) s), d.2⟩)
    (fun g d _ ↦ Subtype.ext rfl)
    (fun h ↦ Subtype.ext (toContinuous_injective (ContinuousDiscs.eq_of_member fun s ↦
      congrArg (fun d ↦ d.1.toContinuous) (h s))))
    fun hC hcov r σ hcommon hagree ↦ by
      obtain ⟨j₀, -⟩ := hcov (stdSimplex.vertex 0)
      obtain ⟨τ, hτ, hτm, hτs⟩ := ContinuousDiscs.exists_glue hC hcov r
        (fun j ↦ (σ j).1.toContinuous)
        (fun j j' ↦ by
          obtain ⟨a, b, e⟩ := hcommon j j'
          exact congrArg (fun d ↦ d.1.map) e)
        fun j j' x h h' ↦ congrArg (fun d ↦ d.1.toContinuous) (hagree j j' x h h')
      exact ⟨⟨ofContinuous τ (hτs fun j i h ↦ ContinuousDisc.isSmooth_ofFamily _),
          show P τ.map from (hτm j₀).symm ▸ (σ j₀).2⟩,
        fun j x ↦ Subtype.ext (toContinuous_injective (hτ j x))⟩

/-- The inclusion of the families smooth along fibres into the continuous ones. -/
def toContinuousMap : space M X U P ⟶ ContinuousDiscs.space M X U P where
  app _ := ↾fun d ↦ ⟨d.1.toContinuous, d.2⟩
  naturality _ _ _ := rfl

instance mono_toContinuousMap : Mono (toContinuousMap M X U P) := by
  have : ∀ L, Mono ((toContinuousMap M X U P).app L) := fun L ↦
    (CategoryTheory.mono_iff_injective _).2 fun d d' e ↦
      Subtype.ext (toContinuous_injective (congrArg Subtype.val e))
  exact NatTrans.mono_of_mono_app _

end DiscsInOpens

end Canon
