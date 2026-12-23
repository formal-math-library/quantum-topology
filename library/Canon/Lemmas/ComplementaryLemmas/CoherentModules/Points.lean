import Canon.Lemmas.ComplementaryLemmas.CoherentModules.PowerTensored
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Over

/-!
# Arrows between diagrams in the fibres

For a map `p : X ⟶ S` and a simplicial set `K` the families of diagrams of `p` are the maps from `K`
to the fibres of `p`.  The arrows between them in the homotopy category come from homotopies that
lie over an edge of `S`.  They restrict along maps `L ⟶ K`, naturally along homotopies.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.ob`: the object given by a diagram in a fibre.
* `ComplementaryLemmas.CoherentModules.arr`, `vert`: the arrow given by a homotopy.
* `ComplementaryLemmas.CoherentModules.res`, `post`: the restriction and the image of an arrow.
* `ComplementaryLemmas.CoherentModules.res_comp_vert`: restriction along a homotopy is natural.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace ComplementaryLemmas

namespace CoherentModules

variable {K L X Y S : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌}

/-- The vertex of the families of diagrams given by a diagram in a fibre. -/
noncomputable def vtx (u : K ⟶ (fibre p s : SSet.{u})) : (power K p) _⦋0⦌ :=
  ⟨(fst K _ ≫ u ≫ (fibre p s).ι, s), by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.yonedaEquiv_symm_zero]
    rfl⟩

/-- The object of the homotopy category of the families of diagrams given by a diagram in a
fibre. -/
noncomputable abbrev ob (u : K ⟶ (fibre p s : SSet.{u})) :
    ((truncation 2).obj (power K p)).HomotopyCategory :=
  HomotopyCategory.mk (vtx u)

/-- The edge of the families of diagrams given by a homotopy over an edge of the base. -/
noncomputable def hEdge {u : K ⟶ (fibre p s : SSet.{u})} {v : K ⟶ (fibre p t : SSet.{u})}
    (e : Edge s t) (H : K ⊗ Δ[1] ⟶ X) (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ H = u ≫ (fibre p s).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p t).ι) : Edge (vtx u) (vtx v) :=
  Edge.mk ⟨(H, e.edge), h⟩
    (Subtype.ext (Prod.ext (by
      change (K ◁ stdSimplex.δ 1) ≫ H = _
      rw [KanHomotopy.whiskerLeft_δ_one, Category.assoc, h₀]
      rfl) e.src_eq))
    (Subtype.ext (Prod.ext (by
      change (K ◁ stdSimplex.δ 0) ≫ H = _
      rw [KanHomotopy.whiskerLeft_δ_zero, Category.assoc, h₁]
      rfl) e.tgt_eq))

/-- The arrow given by a homotopy over an edge of the base. -/
noncomputable def arr {u : K ⟶ (fibre p s : SSet.{u})} {v : K ⟶ (fibre p t : SSet.{u})}
    (e : Edge s t) (H : K ⊗ Δ[1] ⟶ X) (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ H = u ≫ (fibre p s).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p t).ι) : ob u ⟶ ob v :=
  HomotopyCategory.homMk (hEdge e H h h₀ h₁).toTruncated

/-- Every arrow is given by a homotopy over an edge of the base. -/
theorem exists_arr [Quasicategory (power K p)] {u : K ⟶ (fibre p s : SSet.{u})}
    {v : K ⟶ (fibre p t : SSet.{u})} (φ : ob u ⟶ ob v) :
    ∃ (e : Edge s t) (H : K ⊗ Δ[1] ⟶ X) (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
      (h₀ : ι₀ ≫ H = u ≫ (fibre p s).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p t).ι),
        arr e H h h₀ h₁ = φ := by
  obtain ⟨E, rfl⟩ := TwoCells.exists_homMk_eq (x := vtx u) (y := vtx v) φ
  have h₁ := E.src_eq
  have h₂ := E.tgt_eq
  have e₁ : (K ◁ stdSimplex.δ 1) ≫ E.edge.1.1 = fst K _ ≫ u ≫ (fibre p s).ι :=
    congrArg (fun x => x.1.1) h₁
  have e₂ : (K ◁ stdSimplex.δ 0) ≫ E.edge.1.1 = fst K _ ≫ v ≫ (fibre p t).ι :=
    congrArg (fun x => x.1.1) h₂
  rw [KanHomotopy.whiskerLeft_δ_one, Category.assoc] at e₁
  rw [KanHomotopy.whiskerLeft_δ_zero, Category.assoc] at e₂
  have key : ∀ {f g : K ⟶ X}, fst K Δ[0] ≫ f = fst K Δ[0] ≫ g → f = g := fun {f g} h =>
    congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  exact ⟨Edge.mk E.edge.1.2 (congrArg (fun x => x.1.2) h₁) (congrArg (fun x => x.1.2) h₂),
    E.edge.1.1, E.edge.2, key e₁, key e₂, rfl⟩

section Restriction

variable (j : L ⟶ K) {r : S _⦋0⦌} {u : K ⟶ (fibre p s : SSet.{u})} {v : K ⟶ (fibre p t : SSet.{u})}
  {w : K ⟶ (fibre p r : SSet.{u})} {u' : L ⟶ (fibre p s : SSet.{u})}
  {v' : L ⟶ (fibre p t : SSet.{u})} {w' : L ⟶ (fibre p r : SSet.{u})}

/-- The restriction of an arrow along a map of the shapes, with given ends. -/
noncomputable def res (hu : j ≫ u = u') (hv : j ≫ v = v') (φ : ob u ⟶ ob v) : ob u' ⟶ ob v' :=
  match u', v', hu, hv with
  | _, _, rfl, rfl => (toBaseHo (powerPre p j)).map φ

/-- The restriction of a composite. -/
@[reassoc]
theorem res_comp (hu : j ≫ u = u') (hv : j ≫ v = v') (hw : j ≫ w = w') (φ : ob u ⟶ ob v)
    (ψ : ob v ⟶ ob w) : res j hu hv φ ≫ res j hv hw ψ = res j hu hw (φ ≫ ψ) := by
  subst hu hv hw
  exact ((toBaseHo (powerPre p j)).map_comp φ ψ).symm

/-- The restriction of an arrow given by a homotopy. -/
theorem res_arr (hu : j ≫ u = u') (hv : j ≫ v = v') (e : Edge s t) (H : K ⊗ Δ[1] ⟶ X)
    (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ H = u ≫ (fibre p s).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p t).ι) :
    res j hu hv (arr e H h h₀ h₁) = arr e ((j ▷ Δ[1]) ≫ H)
      (by rw [Category.assoc, h, whiskerRight_snd_assoc])
      (by subst hu; exact congrArg (j ≫ ·) h₀) (by subst hv; exact congrArg (j ≫ ·) h₁) := by
  subst hu hv
  rfl

end Restriction

/-- The edge of an identity, as a map out of the interval. -/
theorem yonedaEquiv_symm_id (s : S _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id s).edge = SSet.const s := by
  rw [Equiv.symm_apply_eq]
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => S.map f.op s) (Subsingleton.elim _ _)

/-- The arrow given by a homotopy in a fibre. -/
noncomputable def vert {u v : K ⟶ (fibre p s : SSet.{u})} (H : K ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}))
    (h₀ : ι₀ ≫ H = u) (h₁ : ι₁ ≫ H = v) : ob u ⟶ ob v :=
  arr (Edge.id s) (H ≫ (fibre p s).ι) (by
    rw [Category.assoc, fibre_ι_comp, yonedaEquiv_symm_id]
    rfl) (congrArg (· ≫ (fibre p s).ι) h₀) (congrArg (· ≫ (fibre p s).ι) h₁)

/-- The arrow given by the constant homotopy. -/
theorem vert_fst (u : K ⟶ (fibre p s : SSet.{u})) :
    vert (fst K Δ[1] ≫ u) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) = 𝟙 (ob u) := by
  refine Eq.trans ?_ (HomotopyCategory.homMk_id (V := (truncation 2).obj (power K p)) (vtx u))
  exact congrArg HomotopyCategory.homMk (Truncated.Edge.ext (Subtype.ext (Prod.ext rfl rfl)))

/-- A homotopy of the shapes gives a homotopy of the restrictions. -/
noncomputable def powerHom (p : X ⟶ S) (G : L ⊗ Δ[1] ⟶ K) : power K p ⊗ Δ[1] ⟶ power L p where
  app n := ↾fun x => ⟨(lift (lift (fst L _) (snd L _ ≫ SSet.yonedaEquiv.symm x.2) ≫ G) (snd L _) ≫
    x.1.1.1, x.1.1.2), by rw [Category.assoc, x.1.2, lift_snd_assoc]⟩
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ rfl)
    change lift (lift (fst L _) (snd L _ ≫ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f x.2)) ≫ G)
      (snd L _) ≫ (K ◁ SSet.stdSimplex.map f.unop) ≫ x.1.1.1 = (L ◁ SSet.stdSimplex.map f.unop) ≫
        lift (lift (fst L _) (snd L _ ≫ SSet.yonedaEquiv.symm x.2) ≫ G) (snd L _) ≫ x.1.1.1
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ x.1.1.1) ?_
    have e : SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f x.2) =
        SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x.2 :=
      (SSet.yonedaEquiv_symm_naturality_left f.unop x.2).symm
    rw [e]
    rfl

/-- The ends of the homotopy of restrictions. -/
theorem lift_powerHom (G : L ⊗ Δ[1] ⟶ K) (i : Fin 2) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ powerHom p G =
      powerPre p (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Prod.ext ?_ rfl))
  change lift (lift (fst L _) (snd L _ ≫ SSet.yonedaEquiv.symm
    ((SSet.const (stdSimplex.obj₀Equiv.symm i) : power K p ⟶ Δ[1]).app n x)) ≫ G) (snd L _) ≫
      x.1.1 = ((lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G) ▷ _) ≫ x.1.1
  refine congrArg (· ≫ x.1.1) ?_
  have e : SSet.yonedaEquiv.symm
      ((SSet.const (stdSimplex.obj₀Equiv.symm i) : power K p ⟶ Δ[1]).app n x) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [e]
  rfl

/-- Restriction along a homotopy is natural. -/
theorem res_comp_vert [Quasicategory (power L p)] (G : L ⊗ Δ[1] ⟶ K) {f g : L ⟶ K}
    (h₀ : ι₀ ≫ G = f) (h₁ : ι₁ ≫ G = g) {u : K ⟶ (fibre p s : SSet.{u})}
    {v : K ⟶ (fibre p t : SSet.{u})} {u₀ u₁ : L ⟶ (fibre p s : SSet.{u})}
    {v₀ v₁ : L ⟶ (fibre p t : SSet.{u})} (hu₀ : f ≫ u = u₀) (hu₁ : g ≫ u = u₁) (hv₀ : f ≫ v = v₀)
    (hv₁ : g ≫ v = v₁) (φ : ob u ⟶ ob v) :
    res f hu₀ hv₀ φ ≫ vert (G ≫ v) (by rw [← hv₀, ← h₀, Category.assoc])
      (by rw [← hv₁, ← h₁, Category.assoc]) = vert (G ≫ u) (by rw [← hu₀, ← h₀, Category.assoc])
        (by rw [← hu₁, ← h₁, Category.assoc]) ≫ res g hu₁ hv₁ φ := by
  subst h₀ h₁ hu₀ hu₁ hv₀ hv₁
  have key := (homotopyNatTrans (powerHom p G) (lift_powerHom G 0) (lift_powerHom G 1)).naturality φ
  have e : ∀ {r : S _⦋0⦌} (w : K ⟶ (fibre p r : SSet.{u})),
      (homotopyNatTrans (powerHom p G) (lift_powerHom G 0) (lift_powerHom G 1)).app (ob w) =
        vert (G ≫ w) rfl rfl := fun {r} w => by
    refine congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e))
      (Edge.ext (Subtype.ext (Prod.ext ?_ ?_)))
    · change lift (lift (fst L Δ[1]) (snd L Δ[1] ≫ SSet.yonedaEquiv.symm
        (SSet.yonedaEquiv (𝟙 Δ[1]))) ≫ G) (snd L Δ[1]) ≫ fst K _ ≫ w ≫ (fibre p r).ι =
          (G ≫ w) ≫ (fibre p r).ι
      rw [Equiv.symm_apply_apply]
      rfl
    · exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => S.map f.op r) (Subsingleton.elim _ _)
  rw [e, e] at key
  exact key

/-- Restriction along a composite. -/
theorem res_res {L' : SSet.{u}} [Quasicategory (power K p)] (i : L' ⟶ L) (j : L ⟶ K)
    {u : K ⟶ (fibre p s : SSet.{u})} {v : K ⟶ (fibre p t : SSet.{u})}
    {u' : L ⟶ (fibre p s : SSet.{u})} {v' : L ⟶ (fibre p t : SSet.{u})}
    {u'' : L' ⟶ (fibre p s : SSet.{u})} {v'' : L' ⟶ (fibre p t : SSet.{u})} (hu : j ≫ u = u')
    (hv : j ≫ v = v') (hu' : i ≫ u' = u'') (hv' : i ≫ v' = v'') {k : L' ⟶ K} (hk : i ≫ j = k)
    (φ : ob u ⟶ ob v) :
    res i hu' hv' (res j hu hv φ) = res k (by rw [← hk, Category.assoc, hu, hu'])
      (by rw [← hk, Category.assoc, hv, hv']) φ := by
  subst hk
  obtain ⟨e, H, h, h₀, h₁, rfl⟩ := exists_arr φ
  rw [res_arr, res_arr, res_arr]
  rfl

/-- The restriction of an arrow given by a homotopy in a fibre. -/
theorem res_vert (j : L ⟶ K) {u v : K ⟶ (fibre p s : SSet.{u})} {u' v' : L ⟶ (fibre p s : SSet.{u})}
    (hu : j ≫ u = u') (hv : j ≫ v = v') (H : K ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})) (h₀ : ι₀ ≫ H = u)
    (h₁ : ι₁ ≫ H = v) :
    res j hu hv (vert H h₀ h₁) = vert ((j ▷ Δ[1]) ≫ H) (by subst hu h₀; rfl)
      (by subst hv h₁; rfl) :=
  res_arr _ _ _ _ _ _ _ _

section Post

variable {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) {r : S _⦋0⦌} {u : K ⟶ (fibre p s : SSet.{u})}
  {v : K ⟶ (fibre p t : SSet.{u})} {w : K ⟶ (fibre p r : SSet.{u})}
  {u' : K ⟶ (fibre q s : SSet.{u})} {v' : K ⟶ (fibre q t : SSet.{u})}
  {w' : K ⟶ (fibre q r : SSet.{u})}

/-- The image of an arrow under a map over the base, with given ends. -/
noncomputable def post (hu : u ≫ fibreMap F hF s = u') (hv : v ≫ fibreMap F hF t = v')
    (φ : ob u ⟶ ob v) : ob u' ⟶ ob v' :=
  match u', v', hu, hv with
  | _, _, rfl, rfl => (toBaseHo (powerMap K F hF)).map φ

/-- The image of an arrow given by a homotopy. -/
theorem post_arr (hu : u ≫ fibreMap F hF s = u') (hv : v ≫ fibreMap F hF t = v') (e : Edge s t)
    (H : K ⊗ Δ[1] ⟶ X) (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ H = u ≫ (fibre p s).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p t).ι) :
    post F hF hu hv (arr e H h h₀ h₁) = arr e (H ≫ F) (by rw [Category.assoc, hF, h])
      (by subst hu; exact congrArg (· ≫ F) h₀) (by subst hv; exact congrArg (· ≫ F) h₁) := by
  subst hu hv
  rfl

/-- The image of an arrow given by a homotopy in a fibre. -/
theorem post_vert {v w : K ⟶ (fibre p s : SSet.{u})} (H : K ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}))
    (h₀ : ι₀ ≫ H = v) (h₁ : ι₁ ≫ H = w) : post F hF rfl rfl (vert H h₀ h₁) =
      vert (H ≫ fibreMap F hF s) (by rw [← h₀, Category.assoc]) (by rw [← h₁, Category.assoc]) :=
  post_arr _ _ _ _ _ _ _ _ _

/-- Restriction commutes with maps over the base. -/
theorem post_res [Quasicategory (power K p)] (j : L ⟶ K) {v : K ⟶ (fibre p s : SSet.{u})}
    {w : K ⟶ (fibre p t : SSet.{u})} {v' : L ⟶ (fibre p s : SSet.{u})}
    {w' : L ⟶ (fibre p t : SSet.{u})} (hv : j ≫ v = v') (hw : j ≫ w = w') (φ : ob v ⟶ ob w) :
    post F hF rfl rfl (res j hv hw φ) = res j (by rw [← hv, Category.assoc])
      (by rw [← hw, Category.assoc]) (post F hF rfl rfl φ) := by
  obtain ⟨e, H, h, h₀, h₁, rfl⟩ := exists_arr φ
  rw [res_arr, post_arr, post_arr, res_arr]
  rfl

end Post

end CoherentModules

end ComplementaryLemmas
