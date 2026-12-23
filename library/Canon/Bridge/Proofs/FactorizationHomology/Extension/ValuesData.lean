/-
Coherent functors from prescribed values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.LinearData
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Values

/-!
# Coherent functors from prescribed values

* `LinearStructure.linearData`: a choice of a value at every object gives coherent functors of
  presentable linear categories.
* `valuesTriangle`: the triangle of functors of three chosen values, the cell of those data.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)

/-- The class of a composite of paths is that of two whiskered paths. -/
theorem homClassComp_mk {X Y Z : C} {a a' : X ⟶ Y} {b b' : Y ⟶ Z} (γ : Path a a')
    (δ : Path b b') :
    homClassComp hC (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk δ) =
      .mk ((pathPostcomp hC γ b rfl rfl).trans (pathPrecomp hC a' δ rfl rfl)) := by
  refine Path.Homotopic.Quotient.eq.2 ?_
  have h : Path.Homotopic ((γ.prod (Path.refl b)).trans ((Path.refl a').prod δ)) (γ.prod δ) := by
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl γ) (Path.Homotopy.reflTrans δ)⟩
  have h' := h.symm.map ⟨_, hC X Y Z⟩
  simp only [Path.map_trans] at h'
  exact h'

namespace DiskFunctor.ExtensionData

universe uI v' u'

variable {I : Type uI} {ι : I → C} (S : ExtensionData.{uI, v', u'} F ι)

/-- The isomorphism of a class of paths. -/
def classMap {i j : I} {f g : ι i ⟶ ι j} (c : Path.Homotopic.Quotient f g) : S.fn f ≅ S.fn g :=
  Quotient.lift S.pathMap (fun _ _ h => S.pathMap_congr h) c

theorem classMap_trans {i j : I} {f g h : ι i ⟶ ι j} (α : Path.Homotopic.Quotient f g)
    (β : Path.Homotopic.Quotient g h) :
    S.classMap (α.trans β) = S.classMap α ≪≫ S.classMap β := by
  induction α using Quotient.ind
  induction β using Quotient.ind
  exact S.pathMap_trans _ _

theorem classMap_comp {i j l : I} {f f' : ι i ⟶ ι j} {g g' : ι j ⟶ ι l}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') (x : S.obj i) :
    (S.classMap (homClassComp hC α β)).hom.app x ≫
        (S.mapComp f' g' (f' ≫ g') rfl).hom.app x =
      (S.mapComp f g (f ≫ g) rfl).hom.app x ≫ (S.fn g).map ((S.classMap α).hom.app x) ≫
        (S.classMap β).hom.app ((S.fn f').obj x) := by
  induction α using Quotient.ind with | _ γ =>
  induction β using Quotient.ind with | _ δ =>
  refine (congrArg (fun c => (S.classMap c).hom.app x ≫ _) (homClassComp_mk γ δ)).trans ?_
  change (S.pathMap _).hom.app x ≫ _ = _
  rw [S.pathMap_trans, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    S.mapComp_right f' δ rfl rfl x, ← Category.assoc, S.mapComp_left γ g rfl rfl x,
    Category.assoc]
  rfl

theorem mapComp_congr {i j l : I} (f : ι i ⟶ ι j) (g : ι j ⟶ ι l) {h h' : ι i ⟶ ι l}
    (hh : h = h') (w : f ≫ g = h) (w' : f ≫ g = h') (x : S.obj i) :
    (S.mapComp f g h w).hom.app x =
      eqToHom (by rw [hh]) ≫ (S.mapComp f g h' w').hom.app x := by
  subst hh
  simp

theorem comp_eqToHom_eq {A : Type u'} [Category.{v'} A] {a b c : A} (e : b = c) {u : a ⟶ b}
    {v : a ⟶ c} (h : u ≫ eqToHom e = v) : u = v ≫ eqToHom e.symm := by
  subst e
  simpa using h

theorem mapComp_unit_left {i j : I} (g : ι i ⟶ ι j) (e : S.fn (𝟙 (ι i)) = 𝟭 _)
    (he : S.mapId i = eqToIso e) (h : ι i ⟶ ι j) (w : 𝟙 (ι i) ≫ g = h)
    (e' : S.fn h = S.fn (𝟙 (ι i)) ⋙ S.fn g) :
    S.mapComp (𝟙 (ι i)) g h w = eqToIso e' := by
  obtain rfl : g = h := (Category.id_comp g).symm.trans w
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  have key := S.mapId_comp g x
  rw [he, eqToIso.hom, eqToHom_app, eqToHom_map] at key
  rw [eqToIso.hom, eqToHom_app]
  exact (comp_eqToHom_eq _ key).trans (Category.id_comp _)

theorem mapComp_unit_right {i j : I} (f : ι i ⟶ ι j) (e : S.fn (𝟙 (ι j)) = 𝟭 _)
    (he : S.mapId j = eqToIso e) (h : ι i ⟶ ι j) (w : f ≫ 𝟙 (ι j) = h)
    (e' : S.fn h = S.fn f ⋙ S.fn (𝟙 (ι j))) :
    S.mapComp f (𝟙 (ι j)) h w = eqToIso e' := by
  obtain rfl : f = h := (Category.comp_id f).symm.trans w
  refine Iso.ext (NatTrans.ext (funext fun x => ?_))
  have key := S.mapComp_id f x
  rw [he, eqToIso.hom, eqToHom_app] at key
  rw [eqToIso.hom, eqToHom_app]
  exact (comp_eqToHom_eq _ key).trans (Category.id_comp _)

end DiskFunctor.ExtensionData

namespace DiskFunctor.LinearStructure

variable (pick : ∀ M, L.Pick Large M)

/-- The index of the chosen value at an object. -/
abbrev pickIndex (M : C) : Index L Large :=
  ⟨M, pick M⟩

/-- The coherent functors of a choice of values. -/
def linearData : LinearData k C hC where
  value M := (pick M).value
  fn {M N} f := (extensionData hL).fn (i := pickIndex pick M) (j := pickIndex pick N) f
  good {M N} f := (extensionData hL).good_fn (i := pickIndex pick M) (j := pickIndex pick N) f
  onPath {M N _ _} c :=
    (extensionData hL).classMap (i := pickIndex pick M) (j := pickIndex pick N) c
  onPath_trans {M N _ _ _} α β :=
    (extensionData hL).classMap_trans (i := pickIndex pick M) (j := pickIndex pick N) α β
  onPath_refl {M N} f :=
    (extensionData hL).pathMap_refl (i := pickIndex pick M) (j := pickIndex pick N) f
  fn_id M := fn_id hL (pickIndex pick M)
  comp {M N O} f g := (extensionData hL).mapComp (i := pickIndex pick M) (j := pickIndex pick N)
    (l := pickIndex pick O) f g (f ≫ g) rfl
  comp_natural {M N O _ _ _ _} α β x := (extensionData hL).classMap_comp
    (i := pickIndex pick M) (j := pickIndex pick N) (l := pickIndex pick O) α β x
  comp_assoc {M N O O'} f g h x := by
    refine ((extensionData hL).mapComp_assoc (i₀ := pickIndex pick M) (i₁ := pickIndex pick N)
      (i₂ := pickIndex pick O) (i₃ := pickIndex pick O') f g h (f ≫ g) (g ≫ h)
      ((f ≫ g) ≫ h) rfl rfl rfl (Category.assoc f g h).symm x).trans ?_
    exact (congrArg (· ≫ _) ((extensionData hL).mapComp_congr (i := pickIndex pick M)
      (j := pickIndex pick N) (l := pickIndex pick O') f (g ≫ h) (Category.assoc f g h) _ rfl
      x)).trans (Category.assoc _ _ _)
  comp_id_left {M N} g := (extensionData hL).mapComp_unit_left (i := pickIndex pick M)
    (j := pickIndex pick N) g (fn_id hL _) (mapId_eq hL _) _ rfl _
  comp_id_right {M N} f := (extensionData hL).mapComp_unit_right (i := pickIndex pick M)
    (j := pickIndex pick N) f (fn_id hL _) (mapId_eq hL _) _ rfl _

/-- The triangle of functors of three values. -/
def valuesTriangle {M N O : C} (p : L.Pick Large M) (q : L.Pick Large N) (r : L.Pick Large O)
    {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O} (c : Path.Homotopic.Quotient h (f ≫ g)) : Tri k :=
  ⟨_, _, _,
    PrTensor.PrOp.Fam.Hom.ofFunctor (C := p.value) (D := q.value)
      ((extensionData hL).fn (i := ⟨M, p⟩) (j := ⟨N, q⟩) f) ((extensionData hL).good_fn _),
    PrTensor.PrOp.Fam.Hom.ofFunctor (C := q.value) (D := r.value)
      ((extensionData hL).fn (i := ⟨N, q⟩) (j := ⟨O, r⟩) g) ((extensionData hL).good_fn _),
    PrTensor.PrOp.Fam.Hom.ofFunctor (C := p.value) (D := r.value)
      ((extensionData hL).fn (i := ⟨M, p⟩) (j := ⟨O, r⟩) h) ((extensionData hL).good_fn _),
    compCell (A := p.value) (B := q.value) (D := r.value)
      (H := (extensionData hL).fn (i := ⟨M, p⟩) (j := ⟨O, r⟩) h)
      (F := (extensionData hL).fn (i := ⟨M, p⟩) (j := ⟨N, q⟩) f)
      (G := (extensionData hL).fn (i := ⟨N, q⟩) (j := ⟨O, r⟩) g)
      ((extensionData hL).good_fn _) ((extensionData hL).good_fn _) ((extensionData hL).good_fn _)
      ((extensionData hL).classMap (i := ⟨M, p⟩) (j := ⟨O, r⟩) c ≪≫
        (extensionData hL).mapComp (i := ⟨M, p⟩) (j := ⟨N, q⟩) (l := ⟨O, r⟩) f g (f ≫ g) rfl)⟩

theorem tri_linearData {M N O : C} {f : M ⟶ N} {g : N ⟶ O} {h : M ⟶ O}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    (⟨_, _, _,
        PrTensor.PrOp.Fam.Hom.ofFunctor ((linearData hL pick).fn f) ((linearData hL pick).good f),
        PrTensor.PrOp.Fam.Hom.ofFunctor ((linearData hL pick).fn g) ((linearData hL pick).good g),
        PrTensor.PrOp.Fam.Hom.ofFunctor ((linearData hL pick).fn h) ((linearData hL pick).good h),
        compCell ((linearData hL pick).good h) ((linearData hL pick).good f)
          ((linearData hL pick).good g) ((linearData hL pick).triangleIso c)⟩ : Tri k) =
      valuesTriangle hL (pick M) (pick N) (pick O) c :=
  rfl

end DiskFunctor.LinearStructure

end FactorizationHomology.Bridge

end
