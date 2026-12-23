import Canon.Lemmas.Cluster.MutationClass.Certificate

/-!
# Representatives of the mutation class of `E₆^(1,1)`

The 26 quivers of the mutation class of the 8-vertex quiver `E₆^(1,1)`, up to relabelling of
the vertices and reversal of all arrows, coded as in `Cluster.MutationClass.arcs`.
-/

namespace Cluster.MutationClass.EllipticE6

/-- The representatives of the class of `E₆^(1,1)`. -/
def quivers : Trie :=
  (.node
   (.node
    (.node
     (.node
      (.node
       (.leaf 0x474d925451134490190130481)
       (.leaf 0x1d46499354951444d0240560541))
      (.node
       (.leaf 0x1d36495645510450d135091240530481)
       (.leaf 0x1d464d9254552444d0240560541)))
     (.node
      (.node
       (.leaf 0x5d46499354950440d1240560541)
       (.leaf 0x6749d175590549113409015c1404c1))
      (.leaf 0x1d26459254515350d034c931581)))
    (.node
     (.node
      (.node
       (.leaf 0x474d9254552448d02941404c1)
       (.leaf 0x1d364993545524451034090158150501))
      (.leaf 0x5d36499054115344d424496140530481))
     (.node
      (.node
       (.leaf 0x9d464d9154151454d23449614c5)
       (.leaf 0x74d9164951454d035093240560481))
      (.leaf 0x19d074d9254517348d1340901541404c1))))
   (.node
    (.node
     (.node
      (.node
       (.leaf 0x9d16515354112344d02405504c1)
       (.leaf 0x7559164d52450d034c91240560481))
      (.node
       (.leaf 0x11d174d9164951541103409015c160541)
       (.leaf 0x6741d265150444d725491240530481)))
     (.node
      (.node
       (.leaf 0x3745d36419255514348d72589)
       (.leaf 0x19d5745d464d50440d1240570481))
      (.leaf 0x17499064d55458d1350932485)))
    (.node
     (.node
      (.node
       (.leaf 0x9d16415544911450d034c931501)
       (.leaf 0x6755d474d92545103409015c1))
      (.leaf 0x7559164953444d6250901481))
     (.node
      (.node
       (.leaf 0x5d564d9254114344d62409214c1)
       (.leaf 0x1d56519354911344901581))
      (.leaf 0x7559165152444d3240921581)))))

end Cluster.MutationClass.EllipticE6
