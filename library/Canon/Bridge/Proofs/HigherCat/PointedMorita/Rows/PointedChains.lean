/-
Chains that start at a given object.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.LeftFibration
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullEssential
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Chains that start at a given object

For a vertex `x` of a quasicategory, a chain from `x` is a map out of `Δ[j + 1]` that sends the
first vertex to `x`.  Forgetting the first vertex is a trivial fibration if `x` is strongly
initial, and a left fibration gives a trivial fibration between the chains from a vertex and
those from its image.

## Main definitions and results

* `InfinityCat.chainsFrom`, `InfinityCat.chainsTail`, `InfinityCat.chainsPush`
* `InfinityCat.rlp_chainsTail`
* `InfinityCat.rlp_chainsPush`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A left fibration lifts along an inclusion onto which the source contracts. -/
theorem exists_lift_of_contraction {U : X ⟶ Y} (hU : IsCoCartesianFibration U)
    (hall : ∀ e, IsCoCartesianEdge U e) {K : SSet.{u}} (L : K.Subcomplex) (c : K ⊗ Δ[1] ⟶ K)
    (r : K ⟶ (L : SSet.{u})) (hc₀ : ι₀ ≫ c = r ≫ L.ι) (hc₁ : ι₁ ≫ c = 𝟙 K)
    (hcL : ∀ d (l : K.obj d) (t : (Δ[1] : SSet.{u}).obj d), l ∈ L.obj d → c.app d (l, t) ∈ L.obj d)
    (a : (L : SSet.{u}) ⟶ X) (b : K ⟶ Y) (w : a ≫ U = L.ι ≫ b) :
    ∃ g : K ⟶ X, L.ι ≫ g = a ∧ g ≫ U = b := by
  let cL : (L : SSet.{u}) ⊗ Δ[1] ⟶ (L : SSet.{u}) := Subcomplex.lift (L.ι ▷ Δ[1] ≫ c) (by
    rintro d _ ⟨⟨l, t⟩, rfl⟩
    exact hcL d l.1 t l.2)
  have hcL' : cL ≫ L.ι = L.ι ▷ Δ[1] ≫ c := Subcomplex.lift_ι _ _
  have h₀ : ι₀ ≫ cL = L.ι ≫ r := (cancel_mono L.ι).1 (by
    rw [Category.assoc, hcL', ι₀_comp_assoc, hc₀, Category.assoc])
  have h₁ : ι₁ ≫ cL = 𝟙 (L : SSet.{u}) := (cancel_mono L.ι).1 (by
    rw [Category.assoc, hcL', ι₁_comp_assoc, hc₁, Category.comp_id, Category.id_comp])
  obtain ⟨G, -, hGU, hGL⟩ := hU.exists_lift_cylinder hall L (r ≫ a) (c ≫ b) (cL ≫ a)
    (by rw [reassoc_of% hc₀, Category.assoc, w]) (by rw [Category.assoc, w, reassoc_of% hcL'])
    (by rw [reassoc_of% h₀])
  refine ⟨ι₁ ≫ G, ?_, by rw [Category.assoc, hGU, reassoc_of% hc₁]⟩
  rw [← ι₁_comp_assoc, hGL, reassoc_of% h₁]

/-- The first vertex of a simplex, as a map of a point. -/
abbrev firstVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- A vertex as a map out of a point. -/
noncomputable def vertexHom (x : X _⦋0⦌) : ((ihom (Δ[0] : SSet.{u})).obj X) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (SSet.const x))

/-- The family of a constant map at a point is constant. -/
theorem uncurry_const_vertexHom (T : SSet.{u}) (x : X _⦋0⦌) :
    MonoidalClosed.uncurry (SSet.const (vertexHom x) : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X) =
      SSet.const x := by
  have e : (SSet.const (vertexHom x) : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X) =
      MonoidalClosed.curry (SSet.const x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from T) (vertexHom x), e,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, SSet.comp_const]

/-- Maps carry points to the points of their images. -/
theorem map_vertexHom (f : X ⟶ Y) (x : X _⦋0⦌) :
    ((ihom (Δ[0] : SSet.{u})).map f).app _ (vertexHom x) = vertexHom (f.app _ x) := by
  rw [vertexHom, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right,
    SSet.const_comp]
  rfl

/-- The value of a chain at its first vertex. -/
noncomputable abbrev chainStart (X : SSet.{u}) (n : ℕ) :
    (ihom (Δ[n] : SSet.{u})).obj X ⟶ (ihom (Δ[0] : SSet.{u})).obj X :=
  (MonoidalClosed.pre (firstVertex n)).app X

/-- The chains of `j + 1` composable maps from a vertex. -/
noncomputable abbrev chainsFrom (x : X _⦋0⦌) (j : ℕ) :
    ((ihom (Δ[j + 1] : SSet.{u})).obj X).Subcomplex :=
  fibre (chainStart X (j + 1)) (vertexHom x)

/-- A chain without its first vertex. -/
noncomputable def chainsTail (x : X _⦋0⦌) (j : ℕ) :
    (chainsFrom x j : SSet.{u}) ⟶ (ihom (Δ[j] : SSet.{u})).obj X :=
  (chainsFrom x j).ι ≫ (MonoidalClosed.pre (SSet.stdSimplex.δ 0)).app X

/-- A map sends chains from a vertex to chains from its image. -/
theorem chains_map_comp_start (f : X ⟶ Y) (x : X _⦋0⦌) (j : ℕ) :
    ((chainsFrom x j).ι ≫ (ihom (Δ[j + 1] : SSet.{u})).map f) ≫ chainStart Y (j + 1) =
      SSet.const (vertexHom (f.app _ x)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((MonoidalClosed.pre (firstVertex (j + 1))).naturality f)).trans
      ((Category.assoc _ _ _).symm.trans ?_))
  rw [fibre_ι_comp, SSet.const_comp, map_vertexHom]

/-- The map of chains given by a map. -/
noncomputable def chainsPush (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (hxy : f.app _ x = y)
    (j : ℕ) : (chainsFrom x j : SSet.{u}) ⟶ (chainsFrom y j : SSet.{u}) :=
  Subcomplex.lift ((chainsFrom x j).ι ≫ (ihom (Δ[j + 1] : SSet.{u})).map f)
    (range_le_fibre _ _ _ (by rw [chains_map_comp_start, hxy]))

/-- The family of chains starts at the vertex. -/
theorem uncurry_chains_start {x : X _⦋0⦌} {j : ℕ} {T : SSet.{u}}
    (t : T ⟶ (chainsFrom x j : SSet.{u})) :
    firstVertex (j + 1) ▷ T ≫ MonoidalClosed.uncurry (t ≫ (chainsFrom x j).ι) = SSet.const x := by
  rw [← MonoidalClosed.uncurry_pre_app, Category.assoc, fibre_ι_comp, SSet.comp_const,
    uncurry_const_vertexHom]

/-- A family starting at the vertex gives chains. -/
theorem range_curry_le_chainsFrom {x : X _⦋0⦌} {j : ℕ} {T : SSet.{u}}
    (G : Δ[j + 1] ⊗ T ⟶ X) (hG : firstVertex (j + 1) ▷ T ≫ G = SSet.const x) :
    Subcomplex.range (MonoidalClosed.curry G) ≤ chainsFrom x j := by
  refine range_le_fibre _ _ _ (MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, hG,
    uncurry_const_vertexHom]

/-- The simplices whose chain entry is constant at the first vertex. -/
abbrev firstPart (j d : ℕ) : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).Subcomplex :=
  (SSet.stdSimplex.face {0} : (Δ[j + 1] : SSet.{u}).Subcomplex).preimage (fst _ _)

/-- The boundary in the parameter. -/
abbrev boundaryPart (j d : ℕ) : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).Subcomplex :=
  (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).preimage (snd _ _)

/-- A family on the boundary and a vertex at the start agree to give a map of the two parts. -/
theorem exists_desc_boundary_first {j d : ℕ} {x : X _⦋0⦌}
    (u : (Δ[j + 1] : SSet.{u}) ⊗ (∂Δ[d] : SSet.{u}) ⟶ X)
    (hu : firstVertex (j + 1) ▷ (∂Δ[d] : SSet.{u}) ≫ u = SSet.const x) :
    ∃ f : ((boundaryPart j d ⊔ firstPart j d : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).Subcomplex) :
        SSet.{u}) ⟶ X,
      (∀ {m} (σ : (Δ[j + 1] : SSet.{u}).obj m) (τ : (Δ[d] : SSet.{u}).obj m)
        (hτ : τ ∈ (∂Δ[d]).obj m), f.app m ⟨(σ, τ), Or.inl hτ⟩ = u.app m (σ, ⟨τ, hτ⟩)) ∧
      ∀ {m} (z : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).obj m) (hz : z ∈ (firstPart j d).obj m),
        f.app m ⟨z, Or.inr hz⟩ = X.map (m.unop.const ⦋0⦌ 0).op x := by
  obtain ⟨f, hf₁, hf₂⟩ := SSet.exists_desc_sup (boundaryPart.{u} j d) (firstPart.{u} j d)
    (lift ((boundaryPart j d).ι ≫ fst _ _) (Subcomplex.lift ((boundaryPart j d).ι ≫ snd _ _)
      (by rintro m _ ⟨z, rfl⟩; exact z.2)) ≫ u)
    (SSet.const x) (by
      rintro ⟨⟨m⟩⟩ ⟨σ, τ⟩ hP hQ
      have hσ : σ = (firstVertex (j + 1)).app _ (SSet.stdSimplex.const 0 0 (op ⦋m⦌)) := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        exact (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ σ).1 hQ i)).trans rfl
      exact (congrArg (fun s => u.app _ (s, (⟨τ, hP⟩ : (∂Δ[d] : SSet.{u}).obj _))) hσ).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋m⦌))
          ((SSet.stdSimplex.const 0 0 (op ⦋m⦌), ⟨τ, hP⟩) :
            ((Δ[0] : SSet.{u}) ⊗ (∂Δ[d] : SSet.{u})).obj (op ⦋m⦌))))
  exact ⟨f, fun σ τ hτ => hf₁ (σ, τ) hτ, fun z hz => hf₂ z hz⟩

/-- A map extending the two parts lifts a square against the chains. -/
theorem exists_chains_lift {j d : ℕ} {x : X _⦋0⦌}
    (t : (∂Δ[d] : SSet.{u}) ⟶ (chainsFrom x j : SSet.{u}))
    (G : (Δ[j + 1] : SSet.{u}) ⊗ Δ[d] ⟶ X)
    (hGu : ∀ {m} (σ : (Δ[j + 1] : SSet.{u}).obj m) (τ : (∂Δ[d] : SSet.{u}).obj m),
      G.app m (σ, τ.1) = (MonoidalClosed.uncurry (t ≫ (chainsFrom x j).ι)).app m (σ, τ))
    (hGx : ∀ {m} (z : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).obj m), z ∈ (firstPart j d).obj m →
      G.app m z = X.map (m.unop.const ⦋0⦌ 0).op x) :
    ∃ l : Δ[d] ⟶ (chainsFrom x j : SSet.{u}),
      (∂Δ[d]).ι ≫ l = t ∧ l ≫ (chainsFrom x j).ι = MonoidalClosed.curry G := by
  have hG : firstVertex (j + 1) ▷ Δ[d] ≫ G = SSet.const x := by
    refine SSet.hom_ext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => hGx _ ?_
    exact (SSet.stdSimplex.mem_face_iff _ _).2 fun i => Finset.mem_singleton.2 rfl
  let l : Δ[d] ⟶ (chainsFrom x j : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry G) (range_curry_le_chainsFrom G hG)
  refine ⟨l, (cancel_mono (chainsFrom x j).ι).1 ?_, Subcomplex.lift_ι _ _⟩
  rw [Category.assoc, Subcomplex.lift_ι]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => hGu z.1 z.2

/-- A family on the boundary and a family of tails that agree extend to all chains from a
strongly initial vertex. -/
theorem exists_extension_chains {x : X _⦋0⦌} (hx : IsStronglyInitial x) {j d : ℕ}
    (u : (Δ[j + 1] : SSet.{u}) ⊗ (∂Δ[d] : SSet.{u}) ⟶ X) (v : Δ[j] ⊗ Δ[d] ⟶ X)
    (hu : firstVertex (j + 1) ▷ (∂Δ[d] : SSet.{u}) ≫ u = SSet.const x)
    (hsq : SSet.stdSimplex.δ 0 ▷ (∂Δ[d] : SSet.{u}) ≫ u = Δ[j] ◁ (∂Δ[d]).ι ≫ v) :
    ∃ G : (Δ[j + 1] : SSet.{u}) ⊗ Δ[d] ⟶ X,
      (∀ {m} (σ : (Δ[j + 1] : SSet.{u}).obj m) (τ : (∂Δ[d] : SSet.{u}).obj m),
        G.app m (σ, τ.1) = u.app m (σ, τ)) ∧
      (∀ {m} (z : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).obj m), z ∈ (firstPart j d).obj m →
        G.app m z = X.map (m.unop.const ⦋0⦌ 0).op x) ∧
      SSet.stdSimplex.δ 0 ▷ Δ[d] ≫ G = v := by
  obtain ⟨f, hfu, hfx⟩ := exists_desc_boundary_first u hu
  let P : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).Subcomplex := boundaryPart j d ⊔ firstPart j d
  let Q : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).Subcomplex :=
    (SSet.stdSimplex.face {0}ᶜ : (Δ[j + 1] : SSet.{u}).Subcomplex).preimage (fst _ _)
  have hback : ∀ {m : ℕ} (σ : (Δ[j + 1] : SSet.{u}) _⦋m⦌), (∀ i, σ i ≠ 0) →
      (SSet.stdSimplex.δ 0 : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app _
        ((SSet.stdSimplex.map (SimplexCategory.σ 0) : (Δ[j + 1] : SSet.{u}) ⟶ Δ[j]).app _ σ) = σ :=
    fun σ hσ => SSet.stdSimplex.ext _ _ fun i => by
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (hσ i)
      show Fin.succAbove 0 (Fin.predAbove 0 (σ i)) = σ i
      rw [← hl, Fin.predAbove_zero_succ, Fin.succAbove_zero]
  obtain ⟨g, hgP, hgQ⟩ := SSet.exists_desc_sup P Q f
    (Q.ι ≫ (SSet.stdSimplex.map (SimplexCategory.σ 0)) ▷ Δ[d] ≫ v) (by
      rintro ⟨⟨m⟩⟩ ⟨σ, τ⟩ hP hQ
      have hσ : ∀ i, σ i ≠ 0 := fun i => by simpa using (SSet.stdSimplex.mem_face_iff _ σ).1 hQ i
      rcases hP with hτ | hσ'
      · refine (hfu σ τ hτ).trans ?_
        refine (congrArg (fun s => u.app _ (s, (⟨τ, hτ⟩ : (∂Δ[d] : SSet.{u}).obj _)))
          (hback σ hσ).symm).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋m⦌))
          (((SSet.stdSimplex.map (SimplexCategory.σ 0) : (Δ[j + 1] : SSet.{u}) ⟶ Δ[j]).app _ σ,
            ⟨τ, hτ⟩) : ((Δ[j] : SSet.{u}) ⊗ (∂Δ[d] : SSet.{u})).obj (op ⦋m⦌))
      · exact absurd (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ σ).1 hσ' 0)) (hσ 0))
  have hA : ∀ z : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]) _⦋0⦌, z ∈ (P ⊔ Q).obj (op ⦋0⦌) := by
    rintro ⟨σ, τ⟩
    by_cases h : σ 0 = 0
    · exact Or.inl (Or.inr ((SSet.stdSimplex.mem_face_iff _ σ).2 fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0, h]; exact Finset.mem_singleton_self _))
    · exact Or.inr ((SSet.stdSimplex.mem_face_iff _ σ).2 fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]; simpa using h)
  obtain ⟨G, hG⟩ := hx.exists_extension (P ⊔ Q) hA g (by
    intro n z _ hz
    have h₀ : z.1 0 = 0 := by
      by_contra h
      refine hz (Or.inr ((SSet.stdSimplex.mem_face_iff _ z.1).2 fun i => ?_))
      have hle : z.1 0 ≤ z.1 i :=
        (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone (Fin.zero_le i)
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact fun hi => h (le_antisymm (hle.trans hi.le) (Fin.zero_le _))
    have hfirst : (((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op z) ∈ (firstPart j d).obj (op ⦋0⦌) :=
      (SSet.stdSimplex.mem_face_iff _ _).2 fun i => Finset.mem_singleton.2 h₀
    refine (hgP _ (Or.inr hfirst)).trans ((hfx _ hfirst).trans ?_)
    exact (congrArg (fun k => X.map k x) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (X.map_id_apply _ x))
  have hG' : ∀ {m} (z : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).obj m) (hz : z ∈ (P ⊔ Q).obj m),
      G.app m z = g.app m ⟨z, hz⟩ := fun {m} z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG m) ⟨z, hz⟩
  refine ⟨G, fun σ τ => (hG' _ (Or.inl (Or.inl τ.2))).trans
      ((hgP _ (Or.inl τ.2)).trans (hfu σ τ.1 τ.2)),
    fun z hz => (hG' _ (Or.inl (Or.inr hz))).trans ((hgP _ (Or.inr hz)).trans (hfx z hz)), ?_⟩
  refine SSet.hom_ext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ ?_
  rintro ⟨σ, τ⟩
  have hQ : ((SSet.stdSimplex.δ 0 : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app _ σ, τ) ∈
      Q.obj (op ⦋m⦌) := (SSet.stdSimplex.mem_face_iff _ _).2 fun i => by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact Fin.succ_ne_zero _
  refine (hG' _ (Or.inr hQ)).trans ((hgQ _ hQ).trans (congrArg (fun s => v.app _ (s, τ)) ?_))
  exact SSet.stdSimplex.ext _ _ fun i => Fin.predAbove_zero_succ

/-- Forgetting the first vertex of chains from a strongly initial vertex is a trivial
fibration. -/
theorem rlp_chainsTail {x : X _⦋0⦌} (hx : IsStronglyInitial x) (j : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (chainsTail x j) := by
  rw [SSet.rlp_monomorphisms]
  intro _ _ _ hi
  cases hi with
  | mk d => ?_
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨G, hGu, hGx, hGv⟩ := exists_extension_chains hx
    (MonoidalClosed.uncurry (t ≫ (chainsFrom x j).ι)) (MonoidalClosed.uncurry b)
    (uncurry_chains_start t) (by
      rw [← MonoidalClosed.uncurry_pre_app, Category.assoc, ← MonoidalClosed.uncurry_natural_left]
      exact congrArg MonoidalClosed.uncurry sq.w)
  obtain ⟨l, hl, hlι⟩ := exists_chains_lift t G hGu hGx
  refine ⟨⟨⟨l, hl, ?_⟩⟩⟩
  rw [chainsTail, reassoc_of% hlι]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, hGv]

/-- A left fibration gives a trivial fibration of the chains from a vertex to those from its
image. -/
theorem rlp_chainsPush {U : X ⟶ Y} (hU : IsCoCartesianFibration U)
    (hall : ∀ e, IsCoCartesianEdge U e) {x : X _⦋0⦌} {y : Y _⦋0⦌} (hxy : U.app _ x = y)
    (j : ℕ) : (MorphismProperty.monomorphisms SSet.{u}).rlp (chainsPush U hxy j) := by
  rw [SSet.rlp_monomorphisms]
  intro _ _ _ hi
  cases hi with
  | mk d => ?_
  refine ⟨fun {t b} sq => ?_⟩
  let u := MonoidalClosed.uncurry (t ≫ (chainsFrom x j).ι)
  let v := MonoidalClosed.uncurry (b ≫ (chainsFrom y j).ι)
  obtain ⟨f, hfu, hfx⟩ := exists_desc_boundary_first u (uncurry_chains_start t)
  let P : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).Subcomplex := boundaryPart j d ⊔ firstPart j d
  have hsq : u ≫ U = Δ[j + 1] ◁ (∂Δ[d]).ι ≫ v := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
    refine congrArg MonoidalClosed.uncurry ?_
    rw [Category.assoc, ← reassoc_of% sq.w, chainsPush, Subcomplex.lift_ι]
  have hv := uncurry_chains_start b
  let k : (Δ[j + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[j + 1] := mapOfPair
    ⟨fun a => if a.2 = 0 then 0 else a.1, fun a b h => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.2.trans_eq hb) (Fin.zero_le _)) ha
      · exact h.1⟩
  let c : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]) ⊗ Δ[1] ⟶ Δ[j + 1] ⊗ Δ[d] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ k) (fst _ _ ≫ snd _ _)
  let r : (Δ[j + 1] : SSet.{u}) ⊗ Δ[d] ⟶ (P : SSet.{u}) :=
    Subcomplex.lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd _ _)) (by
      rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
      exact Or.inr ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => Finset.mem_singleton.2 rfl))
  have hc₀ : ι₀ ≫ c = r ≫ P.ι := by
    refine SSet.hom_ext fun M => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨⟨m⟩⟩ := M
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
    show (if (0 : Fin 2) = 0 then (0 : Fin (j + 2)) else z.1 i) = 0
    exact if_pos rfl
  have hc₁ : ι₁ ≫ c = 𝟙 ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]) := by
    refine SSet.hom_ext fun M => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨⟨m⟩⟩ := M
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
    show (if (1 : Fin 2) = 0 then (0 : Fin (j + 2)) else z.1 i) = z.1 i
    exact if_neg (by decide)
  obtain ⟨G, hG, hGU⟩ := exists_lift_of_contraction hU hall P c r hc₀ hc₁ (by
    rintro ⟨⟨m⟩⟩ ⟨σ, τ⟩ s (hτ | hσ)
    · exact Or.inl hτ
    · refine Or.inr ((SSet.stdSimplex.mem_face_iff _ _).2 fun i => ?_)
      change (if s i = 0 then 0 else σ i) ∈ ({0} : Finset (Fin (j + 2)))
      rw [Finset.mem_singleton]
      split_ifs
      · rfl
      · exact Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ σ).1 hσ i))
    f v (by
      refine SSet.hom_ext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨⟨σ, τ⟩, hτ | hσ⟩
      · refine (congrArg (U.app _) (hfu σ τ hτ)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋m⦌))
          ((σ, ⟨τ, hτ⟩) : ((Δ[j + 1] : SSet.{u}) ⊗ (∂Δ[d] : SSet.{u})).obj (op ⦋m⦌))
      · refine (congrArg (U.app _) (hfx _ hσ)).trans ((NatTrans.naturality_apply U _ x).trans ?_)
        refine (congrArg (Y.map _) hxy).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋m⦌))
          ((SSet.stdSimplex.const 0 0 (op ⦋m⦌), τ) :
            ((Δ[0] : SSet.{u}) ⊗ (Δ[d] : SSet.{u})).obj (op ⦋m⦌))).symm.trans
          (congrArg (fun s => v.app _ (s, τ)) ?_)
        exact SSet.stdSimplex.ext _ _ fun i =>
          (Finset.mem_singleton.1 ((SSet.stdSimplex.mem_face_iff _ σ).1 hσ i)).symm)
  have hG' : ∀ {m} (z : ((Δ[j + 1] : SSet.{u}) ⊗ Δ[d]).obj m) (hz : z ∈ P.obj m),
      G.app m z = f.app m ⟨z, hz⟩ := fun {m} z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG m) ⟨z, hz⟩
  obtain ⟨l, hl, hlι⟩ := exists_chains_lift t G
    (fun σ τ => (hG' _ (Or.inl τ.2)).trans (hfu σ τ.1 τ.2))
    (fun z hz => (hG' _ (Or.inr hz)).trans (hfx z hz))
  refine ⟨⟨⟨l, hl, (cancel_mono (chainsFrom y j).ι).1 ?_⟩⟩⟩
  rw [Category.assoc, chainsPush, Subcomplex.lift_ι, reassoc_of% hlι,
    ← MonoidalClosed.curry_natural_right, hGU, MonoidalClosed.curry_uncurry]

end InfinityCat
