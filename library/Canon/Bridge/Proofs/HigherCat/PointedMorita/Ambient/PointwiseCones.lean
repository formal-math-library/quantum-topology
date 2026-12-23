import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTransitivity

/-!
# Extending sections by pointwise colimit cones

Let `j : D₀ ⥤ D` be full and faithful and let the base of a product `X × N(D)` only depend on `X`.
A section with values in quasicategories on `X × N(D₀)` and on `A × N(D)`, for a part `A` of `X`
containing its vertices, extends to `X × N(D)` as soon as, at the first vertex of every new
simplex, the values on `N(D)` are left extended along `j` and stay so along all arrows out of
that vertex.

## Main definitions

* `Canon.NerveSection.constPush`
* `Canon.NerveSection.vertexIncl`

## Main results

* `Canon.NerveSection.exists_extension_firstVertex`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift lift_fst_assoc)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- On a simplex over a constant chain the arrow of a restriction is the transport. -/
theorem lastHom_eq_of_const {B : SSet.{0}} {p : B ⟶ nerve I} {c : I}
    (hp : p = SSet.const (ComposableArrows.mk₀ c)) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : B.obj m) :
    lastHom p g x = eqToHom (show (chain p (B.map g x)).right = (chain p x).right by
      subst hp; rfl) := by
  subst hp
  exact Category.id_comp _

/-- A section over a constant base as a map to the value at that object. -/
def constPush {B : SSet.{0}} {p : B ⟶ nerve I} (s : NerveSection p F) {c : I}
    (hp : p = SSet.const (ComposableArrows.mk₀ c)) :
    SSet.uliftFunctor.{u, 0}.obj B ⟶ F.obj c :=
  s.pushforward (fun {_} x ↦ eqToHom (show (chain p x).right = c by subst hp; rfl))
    fun g x ↦ by rw [lastHom_eq_of_const hp, eqToHom_trans]

variable {X B : SSet.{0}} {p : X ⟶ nerve I}

variable (B) in
/-- The inclusion of a factor at a vertex of the other. -/
abbrev vertexIncl (v : X _⦋0⦌) : B ⟶ X ⊗ B :=
  lift (SSet.const v) (𝟙 B)

/-- At a vertex the base is constant. -/
theorem vertexIncl_comp (v : X _⦋0⦌) :
    vertexIncl B v ≫ fst X B ≫ p = SSet.const (ComposableArrows.mk₀ (chain p v).right) := by
  rw [lift_fst_assoc, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

variable {D D₀ : Type} [SmallCategory D] [SmallCategory D₀]

/-- A map out of the nerve of `D` is left extended along `j` if the cone over each comma category
is a colimit. -/
def IsLeftExtendedMap (j : D₀ ⥤ D) {Y : SSet.{u}}
    (f : SSet.uliftFunctor.{u, 0}.obj (nerve D) ⟶ Y) : Prop :=
  ∀ d : D, SSet.IsColimitCylinder
    (nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (commaProj j d)) ≫ f)
    (f.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩)

/-- A map on the frame of a product with a simplex, left extended at the first vertex, extends. -/
theorem exists_extension_prism {Y : SSet.{u}} [SSet.Quasicategory Y] (j : D₀ ⥤ D) [j.Full]
    [j.Faithful] {m : ℕ} (hm : 0 < m)
    (f : SSet.uliftFunctor.{u, 0}.obj
      ((∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j)) :
        ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex) : SSet.{0}) ⟶ Y)
    (e : nerve D ⟶ ((∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j)) :
        ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex) : SSet.{0}))
    (he : ∀ {k} (x : (nerve D).obj k), (e.app k x).1 =
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : nerve D ⟶ Δ[m]).app k x, x))
    (hf : IsLeftExtendedMap j (SSet.uliftFunctor.{u, 0}.map e ≫ f)) :
    ∃ g, SSet.uliftFunctor.{u, 0}.map
      (∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j)) :
        ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex).ι ≫ g = f := by
  let t : NerveSection (nerveMap (pointBase D)) ((Functor.const (Discrete PUnit.{1})).obj Y) :=
    ofMap (SSet.uliftFunctor.{u, 0}.map e ≫ f)
  obtain ⟨s, hs⟩ := exists_extension_simplex (fun _ ↦ ‹SSet.Quasicategory Y›) j hm (ofMap f) t
    (isLeftExtended_of_toMap t _ rfl hf) fun {k} x h ↦ by
      refine heq_of_eq (congrArg (fun z ↦ f.app k ⟨z⟩) (Subtype.ext ((he x).trans ?_)))
      refine Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) rfl
      ext l
      rfl
  exact ⟨s.toMap, SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun y ↦ hs y.down⟩

variable {A : X.Subcomplex}

/-- A section on `A × N(D)` and `X × N(D₀)`, left extended at the first vertices of the new
simplices, extends. -/
theorem exists_extension_firstVertex (hF : ∀ i, SSet.Quasicategory (F.obj i)) (j : D₀ ⥤ D)
    [j.Full] [j.Faithful] (hA : ∀ v : X _⦋0⦌, v ∈ A.obj _)
    (s : NerveSection ((A.unionProd (SSet.Subcomplex.range (nerveMap j))).ι ≫
      fst X (nerve D) ≫ p) F)
    (hs : ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → x ∉ A.obj _ →
      ∀ (v : X _⦋0⦌), v = X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x →
      ∀ (φ : nerve D ⟶ (A.unionProd (SSet.Subcomplex.range (nerveMap j)) : SSet.{0}))
        (hφ : φ ≫ (A.unionProd (SSet.Subcomplex.range (nerveMap j))).ι = vertexIncl _ v)
        (c : I) (h : (chain p v).right ⟶ c),
        IsLeftExtendedMap j (constPush (s.pullback φ)
          (by rw [← Category.assoc, hφ]; exact vertexIncl_comp v) ≫ F.map h)) :
    ∃ t : NerveSection (fst X (nerve D) ≫ p) F,
      ∀ {k} (z : (A.unionProd (SSet.Subcomplex.range (nerveMap j)) : SSet.{0}).obj k),
        t.app z.1 = s.app z := by
  let K : (nerve D).Subcomplex := SSet.Subcomplex.range (nerveMap j)
  obtain ⟨t, ht, -⟩ := exists_extension_cells_of_map s (fun _ _ ↦ True) fun m x hx hxA f hf ↦ by
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · exact absurd (hA x) hxA
    have := hF (chain p x).right
    let v : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x
    let φ : nerve D ⟶ (A.unionProd K : SSet.{0}) := SSet.Subcomplex.lift (vertexIncl _ v) (by
      rintro k _ ⟨b, rfl⟩
      exact Or.inr ⟨A.map _ (hA v), trivial⟩)
    let e : nerve D ⟶ ((∂Δ[m].unionProd K : ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex) :
        SSet.{0}) :=
      SSet.Subcomplex.lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) (by
        rintro k _ ⟨b, rfl⟩
        refine Or.inr ⟨fun hsur ↦ ?_, trivial⟩
        obtain ⟨l, hl⟩ := hsur (Fin.last m)
        exact hm.ne (congrArg Fin.val hl))
    let h : (chain p v).right ⟶ (chain p x).right :=
      lastHom p (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x
    suffices hE : SSet.uliftFunctor.{u, 0}.map e ≫ f =
        constPush (s.pullback φ) (c := (chain p v).right)
          ((reassoc_of% (SSet.Subcomplex.lift_ι _ _ :
            φ ≫ (A.unionProd K).ι = vertexIncl _ v)) _ |>.trans
            (vertexIncl_comp v)) ≫ F.map h by
      obtain ⟨g, hg⟩ := exists_extension_prism j hm f e (fun _ ↦ rfl)
        (hE ▸ hs m x hx hxA v rfl φ (SSet.Subcomplex.lift_ι _ _) _ h)
      exact ⟨g, hg, trivial⟩
    refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
    have hpt : (cellHom (nerve D) x).app k (e.app k b).1 = (φ.app k b).1 := by
      refine Prod.ext ?_ rfl
      change X.map _ x = X.map _ (X.map _ x)
      rw [← X.map_comp_apply, ← op_comp]
      refine congrArg (fun θ ↦ X.map θ x) (congrArg Quiver.Hom.op ?_)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    refine (hf (e.app k b) (Set.mem_of_eq_of_mem hpt (φ.app k b).2)).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) k) _)
    refine map_app_congr s (x := ⟨_, Set.mem_of_eq_of_mem hpt (φ.app k b).2⟩) (y := φ.app k b)
      (Subtype.ext hpt) _ _ ?_
    show lastHom p _ x = _ ≫ _ ≫ h
    simp only [h, lastHom]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    rfl
  exact ⟨t, ht⟩

end Canon.NerveSection
