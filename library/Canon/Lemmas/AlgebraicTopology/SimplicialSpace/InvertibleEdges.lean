/-
Invertible edges of simplicial spaces under maps.
-/
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Canon.Lemmas.Topology.CubeLifts

/-!
# Invertible edges under maps of simplicial spaces

A map of simplicial spaces preserves composites and invertible edges.  A levelwise weak equivalence
also detects them: an edge is invertible as soon as an edge joined to its image by a path is.

## Main statements

* `CategoryTheory.SimplicialObject.IsInvertible.map`
* `CategoryTheory.SimplicialObject.isInvertible_of_joined_of_isPiBijective`
* `CategoryTheory.SimplicialObject.IsInvertible.of_joined`
-/

universe u

open Opposite Simplicial DeltaGeneratedQuillen

namespace CategoryTheory.SimplicialObject

variable {X Y : SimplicialObject TopCat.{u}} (g : X ⟶ Y)

/-- A map of simplicial spaces commutes with the faces. -/
theorem app_δ {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌) :
    g.app _ (X.δ i s) = Y.δ i (g.app _ s) :=
  ConcreteCategory.congr_hom (δ_naturality g i) s

/-- A map of simplicial spaces commutes with the degeneracies. -/
theorem app_σ {n : ℕ} (i : Fin (n + 1)) (s : X _⦋n⦌) :
    g.app _ (X.σ i s) = Y.σ i (g.app _ s) :=
  ConcreteCategory.congr_hom (σ_naturality g i) s

variable {g}

/-- A map of simplicial spaces sends the class of an edge to the class of its image. -/
theorem IsClassOf.map {f : X _⦋1⦌} {x y : X _⦋0⦌} {a : X.MappingClasses x y}
    (h : X.IsClassOf f a) :
    Y.IsClassOf (g.app _ f) (pi0Map (mapMappingSpace g x y) a) := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨?_, congrArg ZerothHomotopy.mk
    (Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl))⟩
  · rw [← app_δ, ← app_δ]
    exact congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => (g.app _ w.1, g.app _ w.2)) h
  · exact Prod.ext (app_δ g 1 f).symm (app_δ g 0 f).symm

/-- A map of simplicial spaces preserves composites. -/
theorem Composes.map {x y z : X _⦋0⦌} {a : X.MappingClasses x y} {b : X.MappingClasses y z}
    {c : X.MappingClasses x z} (h : X.Composes a b c) :
    Y.Composes (pi0Map (mapMappingSpace g x y) a) (pi0Map (mapMappingSpace g y z) b)
      (pi0Map (mapMappingSpace g x z) c) := by
  obtain ⟨s, p, q, r, hp, hq, hr, h, rfl, rfl, rfl⟩ := h
  refine ⟨g.app _ s, mapMappingSpace g x y p, mapMappingSpace g y z q, mapMappingSpace g x z r,
    ?_, ?_, ?_, fun t => ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact (congrArg (g.app _) hp).trans (app_δ g 2 s)
  · exact (congrArg (g.app _) hq).trans (app_δ g 0 s)
  · exact (congrArg (g.app _) hr).trans (app_δ g 1 s)
  · exact congrArg (g.app _) (h t).1
  · exact congrArg (g.app _) (h t).2.1
  · exact congrArg (g.app _) (h t).2.2

/-- A map of simplicial spaces preserves invertible edges. -/
theorem IsInvertible.map {f : X _⦋1⦌} (hf : X.IsInvertible f) : Y.IsInvertible (g.app _ f) := by
  obtain ⟨x, y, a, b, c, d, ha, hc, hd, hab, hba⟩ := hf
  exact ⟨_, _, _, _, _, _, ha.map, app_σ g 0 x ▸ hc.map, app_σ g 0 y ▸ hd.map, hab.map, hba.map⟩

section Lifts

variable (h₀ : HasCubeLifts (g.app (op ⦋0⦌)).hom) (h₁ : HasCubeLifts (g.app (op ⦋1⦌)).hom)
  (h₂ : HasCubeLifts (g.app (op ⦋2⦌)).hom)

include h₀ h₁ in
/-- If the squares from the boundary of a cube to the maps `g₀` and `g₁` have fillers, then `g` is
injective on the classes of edges between two points. -/
theorem injective_mapMappingSpace (x y : X _⦋0⦌) :
    Function.Injective (pi0Map (mapMappingSpace g x y)) := by
  intro a b hab
  induction a using ZerothHomotopy.rec with | mk p => ?_
  induction b using ZerothHomotopy.rec with | mk q => ?_
  obtain ⟨δ⟩ : Joined (mapMappingSpace g x y p) (mapMappingSpace g x y q) := Quotient.exact hab
  obtain ⟨e, he₀, he₁, he⟩ := h₁.exists_lift_path ⟨fun t => (δ t).1.2.1, by fun_prop⟩ p.1.2.1
    q.1.2.1 (congrArg (fun w => w.1.2.1) δ.source) (congrArg (fun w => w.1.2.1) δ.target)
  have he' : ∀ t, g.app _ (e t) = (δ t).1.2.1 := DFunLike.congr_fun he
  have hδ : ∀ t, (δ t).1.1 0 = (g.app _ (X.δ 1 (e t)), g.app _ (X.δ 0 (e t))) := fun t => by
    rw [app_δ, app_δ, he' t]
    exact (δ t).2.1
  have hδ₁ : ∀ t, ((δ t).1.1 1).1 = g.app _ x := fun t => (Prod.ext_iff.1 (δ t).2.2).1
  have hδ₂ : ∀ t, ((δ t).1.1 1).2 = g.app _ y := fun t => (Prod.ext_iff.1 (δ t).2.2).2
  have hd : ∀ u, (δ 0).1.1 u = (g.app _ (p.1.1 u).1, g.app _ (p.1.1 u).2) := fun u => by
    rw [δ.source]
    rfl
  have hd' : ∀ u, (δ 1).1.1 u = (g.app _ (q.1.1 u).1, g.app _ (q.1.1 u).2) := fun u => by
    rw [δ.target]
    rfl
  obtain ⟨G, hGl, hGr, hGb, hGt, -⟩ := h₀.exists_lift_square
    ⟨fun z => ((δ z.1).1.1 z.2).1, by fun_prop⟩ ⟨fun u => (p.1.1 u).1, by fun_prop⟩
    ⟨fun u => (q.1.1 u).1, by fun_prop⟩ ⟨fun t => X.δ 1 (e t), by fun_prop⟩ (.const _ x)
    ((congrArg (X.δ 1) he₀).trans (Prod.ext_iff.1 p.2.1).1.symm)
    ((congrArg (X.δ 1) he₁).trans (Prod.ext_iff.1 q.2.1).1.symm)
    (Prod.ext_iff.1 p.2.2).1.symm (Prod.ext_iff.1 q.2.2).1.symm
    (fun u => (Prod.ext_iff.1 (hd u)).1) (fun u => (Prod.ext_iff.1 (hd' u)).1)
    (fun t => (Prod.ext_iff.1 (hδ t)).1) fun t => hδ₁ t
  obtain ⟨K, hKl, hKr, hKb, hKt, -⟩ := h₀.exists_lift_square
    ⟨fun z => ((δ z.1).1.1 z.2).2, by fun_prop⟩ ⟨fun u => (p.1.1 u).2, by fun_prop⟩
    ⟨fun u => (q.1.1 u).2, by fun_prop⟩ ⟨fun t => X.δ 0 (e t), by fun_prop⟩ (.const _ y)
    ((congrArg (X.δ 0) he₀).trans (Prod.ext_iff.1 p.2.1).2.symm)
    ((congrArg (X.δ 0) he₁).trans (Prod.ext_iff.1 q.2.1).2.symm)
    (Prod.ext_iff.1 p.2.2).2.symm (Prod.ext_iff.1 q.2.2).2.symm
    (fun u => (Prod.ext_iff.1 (hd u)).2) (fun u => (Prod.ext_iff.1 (hd' u)).2)
    (fun t => (Prod.ext_iff.1 (hδ t)).2) fun t => hδ₂ t
  refine ZerothHomotopy.sound
    { toFun := fun t => ⟨((G.prodMk K).curry t, e t, PUnit.unit), ?_, ?_⟩
      continuous_toFun := Continuous.subtype_mk
        ((G.prodMk K).curry.continuous.prodMk (e.continuous.prodMk continuous_const)) _
      source' := Subtype.ext (Prod.ext (ContinuousMap.ext fun u => Prod.ext (hGl u) (hKl u))
        (Prod.ext he₀ rfl))
      target' := Subtype.ext (Prod.ext (ContinuousMap.ext fun u => Prod.ext (hGr u) (hKr u))
        (Prod.ext he₁ rfl)) }
  · exact Prod.ext (hGb t) (hKb t)
  · exact Prod.ext (hGt t) (hKt t)

include h₀ h₂ in
/-- If the squares from the boundary of a cube to the maps `g₀` and `g₂` have fillers, then a
composite between images of points is the image of a composite. -/
theorem exists_composes_of_composes (x y z : X _⦋0⦌)
    {a : Y.MappingClasses (g.app _ x) (g.app _ y)} {b : Y.MappingClasses (g.app _ y) (g.app _ z)}
    {c : Y.MappingClasses (g.app _ x) (g.app _ z)} (h : Y.Composes a b c) :
    ∃ (a' : X.MappingClasses x y) (b' : X.MappingClasses y z) (c' : X.MappingClasses x z),
      X.Composes a' b' c' ∧ pi0Map (mapMappingSpace g x y) a' = a ∧
        pi0Map (mapMappingSpace g y z) b' = b ∧ pi0Map (mapMappingSpace g x z) c' = c := by
  obtain ⟨s, p, q, r, hp, hq, hr, h, rfl, rfl, rfl⟩ := h
  obtain ⟨L, -, hL⟩ := h₂ 0 ⟨fun b => isEmptyElim b, continuous_of_discreteTopology⟩ (.const _ s)
    fun b => isEmptyElim b
  obtain ⟨s', hs⟩ : ∃ s', g.app _ s' = s := ⟨_, DFunLike.congr_fun hL fun i => i.elim0⟩
  subst hs
  have e₁ : X.δ 1 (X.δ 2 s') = X.δ 1 (X.δ 1 s') :=
    ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) s'
  have e₂ : X.δ 0 (X.δ 2 s') = X.δ 1 (X.δ 0 s') :=
    ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) s'
  have e₀ : X.δ 0 (X.δ 1 s') = X.δ 0 (X.δ 0 s') :=
    ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) s'
  have hp₀ : p.1.1 0 = (g.app _ (X.δ 1 (X.δ 2 s')), g.app _ (X.δ 0 (X.δ 2 s'))) := by
    have h2 := hp.trans (app_δ g 2 s').symm
    exact p.2.1.trans (Prod.ext ((congrArg (Y.δ 1) h2).trans (app_δ g 1 _).symm)
      ((congrArg (Y.δ 0) h2).trans (app_δ g 0 _).symm))
  have hq₀ : q.1.1 0 = (g.app _ (X.δ 1 (X.δ 0 s')), g.app _ (X.δ 0 (X.δ 0 s'))) := by
    have h2 := hq.trans (app_δ g 0 s').symm
    exact q.2.1.trans (Prod.ext ((congrArg (Y.δ 1) h2).trans (app_δ g 1 _).symm)
      ((congrArg (Y.δ 0) h2).trans (app_δ g 0 _).symm))
  obtain ⟨α, hα₀, hα₁, hα⟩ := h₀.exists_lift_path ⟨fun t => (p.1.1 t).1, by fun_prop⟩ _ x
    (Prod.ext_iff.1 hp₀).1 (Prod.ext_iff.1 p.2.2).1
  obtain ⟨β, hβ₀, hβ₁, hβ⟩ := h₀.exists_lift_path ⟨fun t => (p.1.1 t).2, by fun_prop⟩ _ y
    (Prod.ext_iff.1 hp₀).2 (Prod.ext_iff.1 p.2.2).2
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := h₀.exists_lift_path ⟨fun t => (q.1.1 t).2, by fun_prop⟩ _ z
    (Prod.ext_iff.1 hq₀).2 (Prod.ext_iff.1 q.2.2).2
  refine ⟨.mk ⟨(α.prodMk β, X.δ 2 s', PUnit.unit), Prod.ext hα₀ hβ₀, Prod.ext hα₁ hβ₁⟩,
    .mk ⟨(β.prodMk γ, X.δ 0 s', PUnit.unit), Prod.ext (hβ₀.trans e₂) hγ₀, Prod.ext hβ₁ hγ₁⟩,
    .mk ⟨(α.prodMk γ, X.δ 1 s', PUnit.unit), Prod.ext (hα₀.trans e₁) (hγ₀.trans e₀.symm),
      Prod.ext hα₁ hγ₁⟩, ⟨s', _, _, _, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    congrArg ZerothHomotopy.mk ?_, congrArg ZerothHomotopy.mk ?_, congrArg ZerothHomotopy.mk ?_⟩
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Prod.ext (DFunLike.congr_fun hα t)
      (DFunLike.congr_fun hβ t)) (Prod.ext ((app_δ g 2 s').trans hp.symm) rfl))
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Prod.ext
      ((DFunLike.congr_fun hβ t).trans (h t).2.1) (DFunLike.congr_fun hγ t))
        (Prod.ext ((app_δ g 0 s').trans hq.symm) rfl))
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Prod.ext
      ((DFunLike.congr_fun hα t).trans (h t).1) ((DFunLike.congr_fun hγ t).trans (h t).2.2))
        (Prod.ext ((app_δ g 1 s').trans hr.symm) rfl))

include h₀ h₁ h₂ in
/-- If the squares from the boundary of a cube to a map of simplicial spaces have fillers in the
degrees up to two, then an edge is invertible as soon as its image is. -/
theorem isInvertible_of_hasCubeLifts {f : X _⦋1⦌} (hf : Y.IsInvertible (g.app _ f)) :
    X.IsInvertible f := by
  obtain ⟨x', y', a, b, c, d, ⟨hxy, ha⟩, hc, hd, hab, hba⟩ := hf
  obtain rfl : g.app _ (X.δ 1 f) = x' := (app_δ g 1 f).trans (Prod.ext_iff.1 hxy).1
  obtain rfl : g.app _ (X.δ 0 f) = y' := (app_δ g 0 f).trans (Prod.ext_iff.1 hxy).2
  have hinj := fun x y => injective_mapMappingSpace h₀ h₁ x y
  have hcl : ∀ {e : X _⦋1⦌} {x y : X _⦋0⦌} {a : X.MappingClasses x y},
      (X.δ 1 e, X.δ 0 e) = (x, y) →
        Y.IsClassOf (g.app _ e) (pi0Map (mapMappingSpace g x y) a) → X.IsClassOf e a :=
    fun h h' => by
      obtain ⟨h₁, e₁⟩ := h'
      obtain ⟨h₂, e₂⟩ := IsClassOf.map (g := g) ⟨h, rfl⟩
      exact ⟨h, hinj _ _ (e₂.symm.trans e₁)⟩
  have hσ : ∀ x : X _⦋0⦌, (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := fun x =>
    Prod.ext (ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x)
      (ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x)
  obtain ⟨a₁, b₁, c₁, hab₁, ha₁, hb₁, rfl⟩ := exists_composes_of_composes h₀ h₂ _ _ _ hab
  obtain ⟨b₂, a₂, d₂, hba₂, hb₂, ha₂, rfl⟩ := exists_composes_of_composes h₀ h₂ _ _ _ hba
  obtain rfl := hinj _ _ (ha₁.trans ha₂.symm)
  obtain rfl := hinj _ _ (hb₁.trans hb₂.symm)
  subst ha₁
  rw [← app_σ] at hc hd
  exact ⟨_, _, a₁, b₁, c₁, d₂, hcl rfl ⟨hxy, ha⟩, hcl (hσ _) hc, hcl (hσ _) hd, hab₁, hba₂⟩

end Lifts

variable (g) in
/-- The simplicial space of the simplices of `X` together with a path in `Y` that ends at their
image under `g`. -/
def endPathsSpace : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (EndPaths (g.app n).hom)
  map θ := TopCat.ofHom ⟨fun p => ⟨(X.map θ p.1.1, (Y.map θ).hom.comp p.1.2),
      (congrArg (Y.map θ) p.2).trans (ConcreteCategory.congr_hom (g.naturality θ) p.1.1).symm⟩,
    Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      ((ContinuousMap.continuous_postcomp _).comp (by fun_prop))) _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · exact ConcreteCategory.congr_hom (X.map_id n) p.1.1
    · exact ConcreteCategory.congr_hom (Y.map_id n) (p.1.2 t)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun p =>
      Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · exact ConcreteCategory.congr_hom (X.map_comp θ θ') p.1.1
    · exact ConcreteCategory.congr_hom (Y.map_comp θ θ') (p.1.2 t)

variable (g) in
/-- The map to the start of the path. -/
def endPathsSpace.start : endPathsSpace g ⟶ Y where
  app n := TopCat.ofHom (endPathsStart (g.app n).hom)

variable (g) in
/-- The map that forgets the path. -/
def endPathsSpace.point : endPathsSpace g ⟶ X where
  app n := TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩

/-- Along a levelwise weak equivalence, an edge is invertible as soon as an edge joined to its image
by a path is. -/
theorem isInvertible_of_joined_of_isPiBijective (h : ∀ n, IsPiBijective (g.app n).hom)
    {f : X _⦋1⦌} {f' : Y _⦋1⦌} (hf' : Y.IsInvertible f') (hj : Joined f' (g.app _ f)) :
    X.IsInvertible f := by
  obtain ⟨γ⟩ := hj
  let e : (endPathsSpace g) _⦋1⦌ := (⟨(f, γ.toContinuousMap), γ.target⟩ : EndPaths (g.app _).hom)
  have he : (endPathsSpace g).IsInvertible e :=
    isInvertible_of_hasCubeLifts (g := endPathsSpace.start g) (hasCubeLifts_endPathsStart (h _))
      (hasCubeLifts_endPathsStart (h _)) (hasCubeLifts_endPathsStart (h _)) (by
        have : (endPathsSpace.start g).app _ e = f' := γ.source
        rwa [this])
  exact he.map (g := endPathsSpace.point g)

/-- An edge joined by a path to an invertible edge is invertible. -/
theorem IsInvertible.of_joined {f f' : X _⦋1⦌} (hf : X.IsInvertible f) (h : Joined f f') :
    X.IsInvertible f' :=
  isInvertible_of_joined_of_isPiBijective (g := 𝟙 X)
    (fun _ => bijective_of_deformation (.id _) (.id _) (fun _ => rfl) .fst (fun _ => rfl)
      (fun _ => rfl) fun _ _ => rfl) hf h

end CategoryTheory.SimplicialObject
