import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Reduced
import Canon.HigherCat.SegalFunctor
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# The path object of the bar construction of a Γ-space

The bar construction of a Γ-space `G` is `⦋a⦌ ↦ G⟨a⟩`. Its path object is `⦋a⦌ ↦ G⟨a + 1⟩`,
with the projection that forgets the last vertex. Pushing every vertex to the last one contracts
the diagonal of the path object, and the contraction of an element of `G⟨1⟩` lies over the slice
maps of the bar construction.

## Main definitions

* `CobordismProgram.Segal.shift`: adding a last vertex, as a functor of simplices.
* `CobordismProgram.Segal.bar`, `CobordismProgram.Segal.pathObject`,
  `CobordismProgram.Segal.proj`: the bar construction, its path object and the projection.
* `CobordismProgram.Segal.slice`: the slice maps of the bar construction.
* `CobordismProgram.Segal.contraction`: the contraction of the path object.

## Main results

* `CobordismProgram.Segal.incl_contraction_proj`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.SegalGamma

noncomputable section

namespace CobordismProgram.Segal

/-- The number of elements below a threshold, as a value of `cutIndex`. -/
theorem cutIndex_eq {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (j : Fin (m + 1)) (i : ℕ)
    (hi : i ≤ n + 1) (h : ∀ l : Fin (n + 1), f l < j ↔ (l : ℕ) < i) :
    cutIndex f j = Fin.ofNat (n + 1) i := by
  refine congrArg (Fin.ofNat (n + 1)) ?_
  have hc : (Finset.univ.filter fun l => f l < j).card ≤ n + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) fun l => f l < j
  by_contra hne
  have key : ∀ l : Fin (n + 1), (l : ℕ) < (Finset.univ.filter fun l => f l < j).card ↔
      (l : ℕ) < i := fun l => (lt_iff_val_lt_card f j l).symm.trans (h l)
  rcases Nat.lt_or_ge i (Finset.univ.filter fun l => f l < j).card with hlt | hge
  · have := (key ⟨i, by omega⟩).1 hlt
    exact lt_irrefl _ this
  · have := (key ⟨(Finset.univ.filter fun l => f l < j).card, by omega⟩).2
      (show (Finset.univ.filter fun l => f l < j).card < i by omega)
    exact lt_irrefl _ this

/-- The extension of a map of simplices by a last vertex. -/
def shiftHom {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.mk (a.len + 1) ⟶ .mk (b.len + 1) :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last (b.len + 1)) fun i => (f.toOrderHom i).castSucc
      monotone' := fun i j h => by
        induction j using Fin.lastCases with
        | last => simpa using Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (by simp)
          | cast i => simpa using f.toOrderHom.monotone h }

/-- The shift of a map agrees with it on the old vertices. -/
theorem shiftHom_castSucc {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    (shiftHom f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (b.len + 2)) i

/-- The shift of a map keeps the new last vertex. -/
theorem shiftHom_last {a b : SimplexCategory} (f : a ⟶ b) :
    (shiftHom f).toOrderHom (Fin.last (a.len + 1)) = Fin.last (b.len + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (b.len + 2))

/-- Two maps out of a simplex with an added last vertex agree when they do so on both kinds of
vertex. -/
theorem shift_hom_ext {a c : SimplexCategory} {f g : SimplexCategory.mk (a.len + 1) ⟶ c}
    (h : ∀ i : Fin (a.len + 1), f.toOrderHom i.castSucc = g.toOrderHom i.castSucc)
    (hl : f.toOrderHom (Fin.last (a.len + 1)) = g.toOrderHom (Fin.last (a.len + 1))) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.lastCases hl h)))

/-- Adding a last vertex to a simplex, as a functor. -/
def shift : SimplexCategory ⥤ SimplexCategory where
  obj a := .mk (a.len + 1)
  map := shiftHom
  map_id _ := shift_hom_ext (shiftHom_castSucc _) (shiftHom_last _)
  map_comp f g := shift_hom_ext
    (fun i => (shiftHom_castSucc (f ≫ g) i).trans ((congrArg (shiftHom g).toOrderHom
      (shiftHom_castSucc f i)).trans (shiftHom_castSucc g _)).symm)
    ((shiftHom_last (f ≫ g)).trans ((congrArg (shiftHom g).toOrderHom
      (shiftHom_last f)).trans (shiftHom_last g)).symm)

/-- The face forgetting the last vertex. -/
def forgetLast : 𝟭 SimplexCategory ⟶ shift where
  app _ := SimplexCategory.Hom.mk
    { toFun := Fin.castSucc
      monotone' := fun _ _ h => h }
  naturality _ _ f :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      (shiftHom_castSucc f i).symm))

variable (G : SegalGamma ⥤ SSet.{0})

/-- The bar construction of a Γ-space. -/
abbrev bar : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  SegalGamma.ofSimplex ⋙ G

/-- The path object of the bar construction. -/
abbrev pathObject : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  shift.op ⋙ bar G

/-- The projection of the path object. -/
def proj : pathObject G ⟶ bar G :=
  Functor.whiskerRight (NatTrans.op forgetLast) (bar G)

/-- The map of simplices that sends the vertices outside the zero set of `e` to the last one. -/
def pushLast {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k) :
    SimplexCategory.mk (k.unop.len + 1) ⟶ .mk (k.unop.len + 1) :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last _) fun i =>
        if SSet.stdSimplex.asOrderHom e i = 0 then i.castSucc else Fin.last _
      monotone' := fun i j h => by
        induction j using Fin.lastCases with
        | last => simpa using Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (by simp)
          | cast i =>
            have he := (SSet.stdSimplex.asOrderHom e).monotone (Fin.castSucc_le_castSucc_iff.1 h)
            simp only [Fin.lastCases_castSucc]
            split_ifs with hi hj
            · exact h
            · exact Fin.le_last _
            · rename_i hj
              exact absurd (nonpos_iff_eq_zero.1 (hj ▸ he)) hi
            · exact le_rfl }

/-- Pushing moves an old vertex to the last one where the interval is at `1`. -/
theorem pushLast_castSucc {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (i : Fin (k.unop.len + 1)) :
    (pushLast e).toOrderHom i.castSucc =
      if SSet.stdSimplex.asOrderHom e i = 0 then i.castSucc else Fin.last _ :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (k.unop.len + 2)) i

/-- Pushing fixes the last vertex. -/
theorem pushLast_last {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k) :
    (pushLast e).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ => Fin (k.unop.len + 2))

/-- The pushes commute with maps of simplices. -/
theorem shift_map_pushLast {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (e : (Δ[1] : SSet.{0}).obj k) :
    pushLast ((Δ[1] : SSet.{0}).map θ e) ≫ shift.map θ.unop = shift.map θ.unop ≫ pushLast e := by
  refine shift_hom_ext (fun i => ?_) ?_
  · change (shiftHom θ.unop).toOrderHom
        ((pushLast ((Δ[1] : SSet.{0}).map θ e)).toOrderHom i.castSucc) =
      (pushLast e).toOrderHom ((shiftHom θ.unop).toOrderHom i.castSucc)
    rw [pushLast_castSucc, shiftHom_castSucc, pushLast_castSucc]
    by_cases h : SSet.stdSimplex.asOrderHom e (θ.unop.toOrderHom i) = 0
    · rw [if_pos h, if_pos (show SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map θ e) i = 0
        from h), shiftHom_castSucc]
    · rw [if_neg h, if_neg (show ¬ SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map θ e) i = 0
        from h), shiftHom_last]
  · change (shiftHom θ.unop).toOrderHom ((pushLast _).toOrderHom (Fin.last _)) =
      (pushLast e).toOrderHom ((shiftHom θ.unop).toOrderHom (Fin.last _))
    rw [pushLast_last, shiftHom_last, pushLast_last]

/-- Composites of structure maps of the bar construction, on simplices. -/
theorem bar_map_comp {G : SegalGamma ⥤ SSet.{0}} {a b c : SimplexCategoryᵒᵖ} {f : a ⟶ b}
    {g : b ⟶ c} {h : a ⟶ c} (e : f ≫ g = h) {k : SimplexCategoryᵒᵖ} (z : ((bar G).obj a).obj k) :
    ((bar G).map g).app k (((bar G).map f).app k z) = ((bar G).map h).app k z := by
  subst e
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((bar G).map_comp f g) k) z).symm

/-- The contraction of the diagonal of the path object. -/
def contraction :
    Bisimplicial.diag.obj (pathObject G) ⊗ Δ[1] ⟶ Bisimplicial.diag.obj (pathObject G) where
  app k := ↾fun z => (G.map (SegalGamma.ofSimplex.map (pushLast z.2).op)).app k z.1
  naturality k l θ := by
    ext ⟨z, e⟩
    let f := SegalGamma.ofSimplex.map (shift.map θ.unop).op
    change (G.map (SegalGamma.ofSimplex.map (pushLast ((Δ[1] : SSet.{0}).map θ e)).op)).app l
        ((G.obj _).map θ ((G.map f).app k z)) =
      (G.obj _).map θ ((G.map f).app k
        ((G.map (SegalGamma.ofSimplex.map (pushLast e).op)).app k z))
    refine (NatTrans.naturality_apply _ θ _).trans (congrArg _ ?_)
    refine (bar_map_comp rfl z).trans ((bar_map_comp ?_ z).symm)
    exact congrArg Quiver.Hom.op (shift_map_pushLast θ e).symm

/-- The slice maps of the bar construction. -/
def slice : G.obj ((1 : ℕ) : SegalGamma) ⊗ Δ[1] ⟶ Bisimplicial.diag.obj (bar G) where
  app k := ↾fun z =>
    (G.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv z.2).op)).app k z.1
  naturality k l θ := by
    ext ⟨z, e⟩
    change (G.map (SegalGamma.ofSimplex.map
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ e)).op)).app l ((G.obj _).map θ z) =
      (G.obj _).map θ ((G.map (SegalGamma.ofSimplex.map θ)).app k
        ((G.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app k z))
    have he : (SSet.stdSimplex.objEquiv e).op ≫ θ =
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ e)).op := rfl
    refine (NatTrans.naturality_apply _ θ _).trans ?_
    exact congrArg ((G.obj (SegalGamma.ofSimplex.obj l)).map θ)
      (bar_map_comp (G := G) (a := op ⦋1⦌) he z).symm

/-- The inclusion of `G⟨1⟩` in the diagonal of the path object as its degree zero. -/
def incl : G.obj ((1 : ℕ) : SegalGamma) ⟶ Bisimplicial.diag.obj (pathObject G) where
  app k := ↾fun z => (G.map (SegalGamma.ofSimplex.map
    (shift.map (SimplexCategory.isTerminalZero.from k.unop)).op)).app k z
  naturality k l θ := by
    ext z
    change (G.map _).app l ((G.obj _).map θ z) = (G.obj _).map θ ((G.map
      (SegalGamma.ofSimplex.map (shift.map θ.unop).op)).app k ((G.map (SegalGamma.ofSimplex.map
        (shift.map (SimplexCategory.isTerminalZero.from k.unop)).op)).app k z))
    refine (NatTrans.naturality_apply _ θ _).trans (congrArg _
      (bar_map_comp (G := G) (a := op ⦋1⦌) ?_ z).symm)
    exact congrArg Quiver.Hom.op ((shift.map_comp _ _).symm.trans
      (congrArg shift.map (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- The contraction of an element of `G⟨1⟩` lies over its slices. -/
theorem incl_contraction_proj :
    (incl G ▷ Δ[1]) ≫ contraction G ≫ Bisimplicial.diag.map (proj G) = slice G := by
  ext k ⟨z, e⟩
  change (G.map (SegalGamma.ofSimplex.map (forgetLast.app k.unop).op)).app k
    ((G.map (SegalGamma.ofSimplex.map (pushLast e).op)).app k
      ((G.map (SegalGamma.ofSimplex.map
        (shift.map (SimplexCategory.isTerminalZero.from k.unop)).op)).app k z)) =
    (G.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app k z
  refine (congrArg _ (bar_map_comp (G := G) (a := op ⦋1⦌) rfl z)).trans
    (bar_map_comp (G := G) (a := op ⦋1⦌) ?_ z)
  refine congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
  change (shiftHom _).toOrderHom ((pushLast e).toOrderHom i.castSucc) =
    SSet.stdSimplex.asOrderHom e i
  rw [pushLast_castSucc]
  split_ifs with hi
  · rw [shiftHom_castSucc, hi]
    exact Fin.ext (by simp)
  · rw [shiftHom_last]
    exact (Fin.eq_one_of_ne_zero _ hi).symm

end CobordismProgram.Segal
